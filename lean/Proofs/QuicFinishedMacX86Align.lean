import Proofs.QuicFinishedMacX86More

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

theorem Entry.pair (e : Entry os base s) :
    Quic.SendVN.alignedPair (spot s 1552) (s.regs.rbp+616) := by
  refine ⟨?_,e.layout.2.1⟩
  rw [spot,e.stack.index (by decide)]
  have := e.stack.aligned
  omega

structure Aligned (base : Val) (s t : Cpu) (n : Nat) : Prop extends Ready base s t n where
  fromAddr : t.regs.rsi = s.regs.rbp+616
  dest : t.regs.rdi = spot s 1552
  size : t.regs.rdx = 32


def prepareLog (base : Val) : List Event :=
  [⟨base+118,5,[]⟩,⟨base+123,7,[]⟩,⟨base+130,5,[]⟩]

def alignLog (base : Val) : List Event :=
  [⟨base+135,3,[]⟩,⟨base+138,3,[]⟩,⟨base+141,3,[]⟩,⟨base+144,2,[]⟩]

theorem prepare (h : Ready base s t 118) (e : Entry os base s) :
    ∃ u, Path base t (prepareLog base) u ∧ Aligned base s u 135 := by
  have code := h.data.code e
  have pc118 : t.rip = base+118 := h.pc
  have p118 := single118 (s:=t) code pc118 h.live
  let z123 := op118 t
  have pc123 : z123.rip = base+123 := by
    change t.rip+5 = _
    rw [pc118,BitVec.add_assoc];rfl
  have p123 := single123 (s:=z123) code pc123 h.live
  let z130 := op123 z123
  have pc130 : z130.rip = base+130 := by
    change z123.rip+7 = _
    rw [pc123,BitVec.add_assoc];rfl
  have p130 := single130 (s:=z130) code pc130 h.live
  let z135 := op130 z130
  have pc135 : z135.rip = base+135 := by
    change z130.rip+5 = _
    rw [pc130,BitVec.add_assoc];rfl
  have dest : t.regs.rsp+112 = spot s 1552 := by
    rw [h.sp]
    exact plus _ 1440 112
  exact ⟨z135,p118.trans (p123.trans p130),⟨⟨pc135,h.live,h.df,h.sp,h.dst,h.tls,h.data⟩,
    congrArg (fun x : Val => x+616) h.tls,dest,rfl⟩⟩

theorem align (h : Aligned base s t 135) (e : Entry os base s) :
    ∃ u, Path base t (alignLog base) u ∧ Aligned base s u 146 := by
  have code := h.data.code e
  have pc135 : t.rip = base+135 := h.pc
  have p135 := single135 (s:=t) code pc135 h.live
  let z138 := op135 t
  have pc138 : z138.rip = base+138 := by
    change t.rip+3 = _
    rw [pc135,BitVec.add_assoc];rfl
  have p138 := single138 (s:=z138) code pc138 h.live
  let z141 := op138 z138
  have pc141 : z141.rip = base+141 := by
    change z138.rip+3 = _
    rw [pc138,BitVec.add_assoc];rfl
  have p141 := single141 (s:=z141) code pc141 h.live
  let z144 := op141 z141
  have pc144 : z144.rip = base+144 := by
    change z141.rip+3 = _
    rw [pc141,BitVec.add_assoc];rfl
  have p144 := single144 (s:=z144) code pc144 h.live
  have al : Quic.SendVN.alignedPair t.regs.rdi t.regs.rsi := by
    rw [h.dest,h.fromAddr]
    exact e.pair
  have no : Cc.ne.eval z144.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((t.regs.rdi ||| t.regs.rsi) &&& 7)
      z141.undefBit.1 z141.flags) = _
    rw [Quic.ExpandLabel.X86_64.flagEq,decide_eq_true al];rfl
  unfold op144 at p144
  rw [no,if_neg (by decide)] at p144
  have pc146 : z144.rip+2 = base+146 := by rw [pc144,BitVec.add_assoc];rfl
  exact ⟨{z144 with rip := z144.rip+2#64},p135.trans (p138.trans (p141.trans p144)),
    ⟨⟨pc146,h.live,h.df,h.sp,h.dst,h.tls,h.data⟩,h.fromAddr,h.dest,h.size⟩⟩

end Quic.FinishedMac.X86_64
