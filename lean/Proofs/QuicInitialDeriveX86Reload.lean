import Proofs.QuicInitialDeriveX86Salt

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


def saltReloadLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+115,8,[(.read,spot s 1536+320,8)]⟩,⟨base+123,8,[(.read,spot s 1536+328,8)]⟩,⟨base+131,2,[]⟩]

theorem saltReload (e : Entry os base s) (h : At base s t 115) :
    ∃ u, Path base t (saltReloadLog base s) u ∧ At base s u 141 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc115 : t.rip = base+115 := h.pc
  have p115 := single115 (s:=t) code pc115 h.live
  let z123 := op115 t
  have pc123 : z123.rip = base+123 := by
    change t.rip+8 = _
    rw [pc115,BitVec.add_assoc];rfl
  have p123 := single123 (s:=z123) code pc123 h.live
  let z131 := op123 z123
  have pc131 : z131.rip = base+131 := by
    change z123.rip+8 = _
    rw [pc123,BitVec.add_assoc];rfl
  have pc141 : z131.rip+2#64+8 = base+141 := by
    rw [pc131,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p131 := single131 (s:=z131) code pc131 h.live
  have b : z123.regs.rsp = spot s 1536 := h.sp
  rw [h.sp] at p115
  rw [b] at p123
  have valid : canonical (base+141) = true := e.codeValid 141 (by decide)
  unfold op131 Cpu.setRipChecked at p131
  rw [pc141,valid,if_pos rfl] at p131
  exact ⟨_,p115.trans (p123.trans p131),⟨rfl,h.live,h.df,h.sp,h.size,h.dst,h.cid,h.fixed⟩,rfl⟩

def cidReloadLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+220,8,[(.read,spot s 1536+320,8)]⟩,⟨base+228,8,[(.read,spot s 1536+328,8)]⟩,⟨base+236,2,[]⟩]

theorem cidReload (e : Entry os base s) (h : At base s t 220) :
    ∃ u, Path base t (cidReloadLog base s) u ∧ At base s u 246 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc220 : t.rip = base+220 := h.pc
  have p220 := single220 (s:=t) code pc220 h.live
  let z228 := op220 t
  have pc228 : z228.rip = base+228 := by
    change t.rip+8 = _
    rw [pc220,BitVec.add_assoc];rfl
  have p228 := single228 (s:=z228) code pc228 h.live
  let z236 := op228 z228
  have pc236 : z236.rip = base+236 := by
    change z228.rip+8 = _
    rw [pc228,BitVec.add_assoc];rfl
  have pc246 : z236.rip+2#64+8 = base+246 := by
    rw [pc236,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p236 := single236 (s:=z236) code pc236 h.live
  have b : z228.regs.rsp = spot s 1536 := h.sp
  rw [h.sp] at p220
  rw [b] at p228
  have valid : canonical (base+246) = true := e.codeValid 246 (by decide)
  unfold op236 Cpu.setRipChecked at p236
  rw [pc246,valid,if_pos rfl] at p236
  exact ⟨_,p220.trans (p228.trans p236),⟨rfl,h.live,h.df,h.sp,h.size,h.dst,h.cid,h.fixed⟩,rfl⟩

end Quic.InitialDerive.X86_64
