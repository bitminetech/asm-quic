import Expected.QuicShellNowModel

namespace Quic.ShellNow
open Quic.Winsock (Arch plus)
open Quic.HeapFree.Registered (Event)

def leadPlan (p : Key) : Arch → List Event
  | .arm =>
    let f := p.frame .arm
    [⟨plus p.entry 0,4,[(.write,p.sp - 16,16)]⟩,
     ⟨plus p.entry 4,4,[]⟩,
     ⟨plus p.entry 8,4,[]⟩,
     ⟨plus p.entry 12,4,[(.write,f+16,8)]⟩,
     ⟨plus p.entry 16,4,[]⟩,
     ⟨plus p.entry 20,4,[]⟩,
     ⟨plus (p.stub .counter) 0,4,[]⟩,
     ⟨plus (p.stub .counter) 4,4,[(.read,p.slot .counter,8)]⟩,
     ⟨plus (p.stub .counter) 8,4,[]⟩]
  | .x86 =>
    let f := p.frame .x86
    [⟨plus p.entry 0,4,[]⟩,
     ⟨plus p.entry 4,5,[]⟩,
     ⟨plus p.entry 9,5,[(.write,f-8,8)]⟩,
     ⟨plus (p.stub .counter) 0,6,[(.read,p.slot .counter,8)]⟩]

def middlePlan (p : Key) : Arch → List Event
  | .arm =>
    [⟨plus p.entry 24,4,[]⟩,
     ⟨plus p.entry 28,4,[]⟩,
     ⟨plus (p.stub .frequency) 0,4,[]⟩,
     ⟨plus (p.stub .frequency) 4,4,[(.read,p.slot .frequency,8)]⟩,
     ⟨plus (p.stub .frequency) 8,4,[]⟩]
  | .x86 =>
    let f := p.frame .x86
    [⟨plus p.entry 14,5,[]⟩,
     ⟨plus p.entry 19,5,[(.write,f-8,8)]⟩,
     ⟨plus (p.stub .frequency) 0,6,[(.read,p.slot .frequency,8)]⟩]

def tailPlan (p : Key) : Arch → List Event
  | .arm =>
    let f := p.frame .arm
    [⟨plus p.entry 32,4,[(.read,f,8)]⟩,
     ⟨plus p.entry 36,4,[(.read,f+8,8)]⟩,
     ⟨plus p.entry 40,4,[]⟩,
     ⟨plus p.entry 44,4,[]⟩,
     ⟨plus p.entry 48,4,[]⟩,
     ⟨plus p.entry 52,4,[]⟩,
     ⟨plus p.entry 56,4,[]⟩,
     ⟨plus p.entry 60,4,[]⟩,
     ⟨plus p.entry 64,4,[]⟩,
     ⟨plus p.entry 68,4,[]⟩,
     ⟨plus p.entry 72,4,[(.read,f+16,8)]⟩,
     ⟨plus p.entry 76,4,[(.write,p.output,8)]⟩,
     ⟨plus p.entry 80,4,[]⟩,
     ⟨plus p.entry 84,4,[]⟩,
     ⟨plus p.entry 88,4,[(.read,p.sp - 16,16)]⟩,
     ⟨plus p.entry 92,4,[]⟩]
  | .x86 =>
    let f := p.frame .x86
    [⟨plus p.entry 24,5,[(.read,f+32,8)]⟩,
     ⟨plus p.entry 29,5,[]⟩,
     ⟨plus p.entry 34,3,[]⟩,
     ⟨plus p.entry 37,5,[(.read,f+40,8)]⟩,
     ⟨plus p.entry 42,3,[(.write,p.output,8)]⟩,
     ⟨plus p.entry 45,2,[]⟩,
     ⟨plus p.entry 47,4,[]⟩,
     ⟨plus p.entry 51,1,[(.read,p.sp,8)]⟩]

end Quic.ShellNow
