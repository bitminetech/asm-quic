import Expected.QuicShellFcntlModel

namespace Quic.ShellFcntl
open Quic.HeapFree.Registered (Event)

def leadPlan (p : Key) : Arch → List Event
  | .arm =>
    let f := p.frame .arm
    [⟨plus p.entry 0,4,[(.write,p.sp - 16,16)]⟩,
     ⟨plus p.entry 4,4,[]⟩,
     ⟨plus p.entry 8,4,[]⟩,
     ⟨plus p.entry 12,4,[(.write,f+8,8)]⟩,
     ⟨plus p.entry 16,4,[(.read,p.input+16,8)]⟩,
     ⟨plus p.entry 20,4,[(.read,p.input+8,8)]⟩,
     ⟨plus p.entry 24,4,[(.read,p.input,8)]⟩,
     ⟨plus p.entry 28,4,[(.write,f,8)]⟩,
     ⟨plus p.entry 32,4,[]⟩,
     ⟨plus p.stub 0,4,[]⟩,
     ⟨plus p.stub 4,4,[(.read,p.slot,8)]⟩,
     ⟨plus p.stub 8,4,[]⟩]
  | .x86 =>
    let f := p.frame .x86
    [⟨plus p.entry 0,4,[]⟩,
     ⟨plus p.entry 4,4,[(.write,f,8)]⟩,
     ⟨plus p.entry 8,4,[(.read,p.input+16,8)]⟩,
     ⟨plus p.entry 12,4,[(.read,p.input+8,8)]⟩,
     ⟨plus p.entry 16,3,[(.read,p.input,8)]⟩,
     ⟨plus p.entry 19,2,[]⟩,
     ⟨plus p.entry 21,5,[(.write,f-8,8)]⟩,
     ⟨plus p.stub 0,6,[(.read,p.slot,8)]⟩]

def tailPlan (p : Key) : Arch → List Event
  | .arm =>
    let f := p.frame .arm
    [⟨plus p.entry 36,4,[(.read,f+8,8)]⟩,
     ⟨plus p.entry 40,4,[]⟩,
     ⟨plus p.entry 44,4,[(.write,p.output,8)]⟩,
     ⟨plus p.entry 48,4,[]⟩,
     ⟨plus p.entry 52,4,[]⟩,
     ⟨plus p.entry 56,4,[(.read,p.sp - 16,16)]⟩,
     ⟨plus p.entry 60,4,[]⟩]
  | .x86 =>
    let f := p.frame .x86
    [⟨plus p.entry 26,4,[(.read,f,8)]⟩,
     ⟨plus p.entry 30,2,[]⟩,
     ⟨plus p.entry 32,3,[(.write,p.output,8)]⟩,
     ⟨plus p.entry 35,2,[]⟩,
     ⟨plus p.entry 37,4,[]⟩,
     ⟨plus p.entry 41,1,[(.read,p.sp,8)]⟩]

end Quic.ShellFcntl
