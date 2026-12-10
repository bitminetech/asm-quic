.text
.globl _start
_start:
#if defined(__x86_64__)
    call quic_vput_vectors
    mov %eax, %edi
    mov $60, %eax
    syscall
#elif defined(__aarch64__)
    bl quic_vput_vectors
    mov x8, #93
    svc #0
#elif defined(__riscv) && __riscv_xlen == 64
    call quic_vput_vectors
    li a7, 93
    ecall
#else
#error unsupported ISA
#endif
