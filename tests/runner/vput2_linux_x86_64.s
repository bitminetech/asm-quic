/* Exercise the actual local helper in a test-only copy of quic.o. */
.text
.globl _start
_start:
    xor %r12d, %r12d
1:
    xor %eax, %eax
    or %r12, %rax
    mov %rax, input(%rip)
    movq $-1, output(%rip)
    lea input(%rip), %rdi
    lea output(%rip), %rsi
    call quic_vput2
    test %rax, %rax
    jne 2f
    mov %r12d, %eax
    shr $8, %eax
    or $0x40, %eax
    cmp %al, output(%rip)
    jne 2f
    cmp %r12b, output+1(%rip)
    jne 2f
    cmpw $-1, output+2(%rip)
    jne 2f
    cmpl $-1, output+4(%rip)
    jne 2f
    inc %r12d
    cmp $0x4000, %r12d
    jne 1b
    xor %edi, %edi
    jmp 3f
2:
    mov $1, %edi
3:
    mov $60, %eax
    syscall
.data
.p2align 3
input: .zero 8
.p2align 3
output: .zero 8
