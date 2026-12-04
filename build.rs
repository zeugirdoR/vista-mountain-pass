use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=cuda/gh200_sieve.cu");
    println!("cargo:rustc-check-cfg=cfg(has_cuda)");

    if env::var("VISTA_DISABLE_CUDA").unwrap_or_default() == "1" {
        println!("cargo:warning=CUDA explicitly disabled via VISTA_DISABLE_CUDA=1 (using multi-core CPU sieve)");
        return;
    }

    let nvcc = env::var("NVCC").unwrap_or_else(|_| "nvcc".to_string());
    let nvcc_ok = Command::new(&nvcc)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);

    if !nvcc_ok {
        println!("cargo:warning=nvcc not found in PATH; building pure multi-core CPU edition (load `module load cuda` on TACC Vista for GH200 H200 acceleration)");
        return;
    }

    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let obj_path = out_dir.join("gh200_sieve.o");
    let lib_path = out_dir.join("libgh200_sieve.a");

    // Default to NVIDIA Hopper GH200 `sm_90a` on TACC Vista (overrideable via VISTA_CUDA_ARCH)
    let arch = env::var("VISTA_CUDA_ARCH").unwrap_or_else(|_| "sm_90a".to_string());

    let mut nvcc_args = vec![
        "-O3".to_string(),
        format!("-arch={arch}"),
        "--allow-unsupported-compiler".to_string(),
        "--use_fast_math".to_string(),
        "-Xcompiler".to_string(),
        "-fPIC".to_string(),
        "-c".to_string(),
        "cuda/gh200_sieve.cu".to_string(),
        "-o".to_string(),
    ];
    if std::path::Path::new("/usr/bin/g++").exists() {
        nvcc_args.insert(0, "/usr/bin/g++".to_string());
        nvcc_args.insert(0, "-ccbin".to_string());
    }

    let mut status = Command::new(&nvcc)
        .args(&nvcc_args)
        .arg(&obj_path)
        .status()
        .expect("Failed to invoke nvcc");

    if !status.success() {
        // Fallback to sm_90 if toolkit does not recognize sm_90a
        status = Command::new(&nvcc)
            .args([
                "-O3",
                "-arch=sm_90",
                "--allow-unsupported-compiler",
                "-Xcompiler",
                "-fPIC",
                "-c",
                "cuda/gh200_sieve.cu",
                "-o",
            ])
            .arg(&obj_path)
            .status()
            .expect("Failed to invoke nvcc fallback");
    }

    if !status.success() {
        println!("cargo:warning=nvcc compilation failed; falling back to multi-core CPU sieve");
        return;
    }

    let ar_status = Command::new("ar")
        .args(["crus"])
        .arg(&lib_path)
        .arg(&obj_path)
        .status()
        .expect("Failed to invoke ar");
    assert!(ar_status.success(), "ar failed to archive libgh200_sieve.a");

    println!("cargo:rustc-cfg=has_cuda");
    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=gh200_sieve");

    if let Ok(cuda_home) = env::var("CUDA_HOME").or_else(|_| env::var("TACC_CUDA_DIR")) {
        println!("cargo:rustc-link-search=native={cuda_home}/lib64");
        println!("cargo:rustc-link-search=native={cuda_home}/lib");
    }
    if let Ok(tacc_cuda_lib) = env::var("TACC_CUDA_LIB") {
        println!("cargo:rustc-link-search=native={tacc_cuda_lib}");
    }
    println!("cargo:rustc-link-lib=dylib=cudart");
    println!("cargo:rustc-link-lib=dylib=stdc++");
}
