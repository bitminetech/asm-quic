import Expected.QuicWinsockModel

namespace Quic.Winsock
open Quic.HeapFree.Registered (Event)

def leadPlan (p : Key) : Arch → Service → List Event
  | .arm, .startup =>
    [⟨plus p.entry 0,4,[(.write,p.sp - 16,16)]⟩,
     ⟨plus p.entry 4,4,[]⟩,
     ⟨plus p.entry 8,4,[]⟩,
     ⟨plus p.entry 12,4,[]⟩,
     ⟨plus p.entry 16,4,[]⟩,
     ⟨plus p.entry 20,4,[]⟩,
     ⟨plus p.stub 0,4,[]⟩,
     ⟨plus p.stub 4,4,[(.read,p.slot,8)]⟩,
     ⟨plus p.stub 8,4,[]⟩]
  | .arm, .reset =>
    let f := p.frame .arm .reset
    [⟨plus p.entry 0,4,[(.write,p.sp - 16,16)]⟩,
     ⟨plus p.entry 4,4,[]⟩,
     ⟨plus p.entry 8,4,[]⟩,
     ⟨plus p.entry 12,4,[(.read,p.input,8)]⟩,
     ⟨plus p.entry 16,4,[(.write,f+8,8)]⟩,
     ⟨plus p.entry 20,4,[(.write,f,8)]⟩,
     ⟨plus p.entry 24,4,[(.write,f+16,4)]⟩,
     ⟨plus p.entry 28,4,[]⟩,
     ⟨plus p.entry 32,4,[]⟩,
     ⟨plus p.entry 36,4,[]⟩,
     ⟨plus p.entry 40,4,[]⟩,
     ⟨plus p.entry 44,4,[]⟩,
     ⟨plus p.entry 48,4,[]⟩,
     ⟨plus p.entry 52,4,[]⟩,
     ⟨plus p.entry 56,4,[]⟩,
     ⟨plus p.entry 60,4,[]⟩,
     ⟨plus p.stub 0,4,[]⟩,
     ⟨plus p.stub 4,4,[(.read,p.slot,8)]⟩,
     ⟨plus p.stub 8,4,[]⟩]
  | .x86, .startup =>
    let f := p.frame .x86 .startup
    [⟨plus p.entry 0,7,[]⟩,
     ⟨plus p.entry 7,5,[]⟩,
     ⟨plus p.entry 12,5,[]⟩,
     ⟨plus p.entry 17,5,[(.write,f-8,8)]⟩,
     ⟨plus p.stub 0,6,[(.read,p.slot,8)]⟩]
  | .x86, .reset =>
    let f := p.frame .x86 .reset
    [⟨plus p.entry 0,4,[]⟩,
     ⟨plus p.entry 4,8,[(.write,f+72,4)]⟩,
     ⟨plus p.entry 12,3,[(.read,p.input,8)]⟩,
     ⟨plus p.entry 15,5,[]⟩,
     ⟨plus p.entry 20,5,[]⟩,
     ⟨plus p.entry 25,6,[]⟩,
     ⟨plus p.entry 31,9,[(.write,f+32,8)]⟩,
     ⟨plus p.entry 40,9,[(.write,f+40,8)]⟩,
     ⟨plus p.entry 49,5,[]⟩,
     ⟨plus p.entry 54,5,[(.write,f+48,8)]⟩,
     ⟨plus p.entry 59,9,[(.write,f+56,8)]⟩,
     ⟨plus p.entry 68,9,[(.write,f+64,8)]⟩,
     ⟨plus p.entry 77,5,[(.write,f-8,8)]⟩,
     ⟨plus p.stub 0,6,[(.read,p.slot,8)]⟩]

def tailPlan (p : Key) : Arch → Service → List Event
  | .arm, .startup =>
    [⟨plus p.entry 24,4,[]⟩,
     ⟨plus p.entry 28,4,[]⟩,
     ⟨plus p.entry 32,4,[(.read,p.sp - 16,16)]⟩,
     ⟨plus p.entry 36,4,[]⟩]
  | .arm, .reset =>
    let f := p.frame .arm .reset
    [⟨plus p.entry 64,4,[(.read,f+8,8)]⟩,
     ⟨plus p.entry 68,4,[]⟩,
     ⟨plus p.entry 72,4,[(.write,p.output,8)]⟩,
     ⟨plus p.entry 76,4,[]⟩,
     ⟨plus p.entry 80,4,[]⟩,
     ⟨plus p.entry 84,4,[(.read,p.sp - 16,16)]⟩,
     ⟨plus p.entry 88,4,[]⟩]
  | .x86, .startup =>
    [⟨plus p.entry 22,2,[]⟩,
     ⟨plus p.entry 24,7,[]⟩,
     ⟨plus p.entry 31,1,[(.read,p.sp,8)]⟩]
  | .x86, .reset =>
    [⟨plus p.entry 82,2,[]⟩,
     ⟨plus p.entry 84,3,[(.write,p.output,8)]⟩,
     ⟨plus p.entry 87,2,[]⟩,
     ⟨plus p.entry 89,4,[]⟩,
     ⟨plus p.entry 93,1,[(.read,p.sp,8)]⟩]

end Quic.Winsock
