/* Check boundary widths and status in the built local helper. */
.text
.globl _start
_start:
    lea cases(%rip), %r12
    mov $8, %r13d
1:  mov (%r12), %rax
    mov %rax, input(%rip)
    movq $-1, output(%rip)
    lea input(%rip), %rdi
    lea output(%rip), %rsi
    call quic_vlen
    test %rax, %rax
    jne 2f
    cmpq $0x12345678, before(%rip)
    jne 2f
    cmpq $0x12345678, after(%rip)
    jne 2f
    mov output(%rip), %rax
    cmp 8(%r12), %rax
    jne 2f
    mov input(%rip), %rax
    cmp (%r12), %rax
    jne 2f
    add $16, %r12
    dec %r13d
    jne 1b
    xor %edi, %edi
    jmp 3f
2:  mov $1, %edi
3:  mov $60, %eax
    syscall
.data
.p2align 3
cases:
.quad 0, 1, 63, 1, 64, 2, 16383, 2, 16384, 4, 1073741823, 4, 1073741824, 8, 4611686018427387903, 8
input: .zero 8
before: .quad 0x12345678
output: .zero 8
after: .quad 0x12345678
