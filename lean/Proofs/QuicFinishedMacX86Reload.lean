import Proofs.QuicFinishedMacX86Copy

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

open Quic.ExpandLabel (collect_eq)

theorem Packed.code (h : Packed base s m) (e : Entry os base s) :
    readsImage m.read base (x86Image (win os)) := by
  intro i hi
  have f := e.codeSeparate i (by rwa [imageLength] at hi)
  exact (h.result.frame _ (e.off.mp f.1) f.2.1).trans (e.code _ hi)

theorem Packed.keep (h : Packed base s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read) (hi : i+n ≤ 1768)
    (apart : i+n ≤ 1472 ∨ 1584 ≤ i) : Packed base s l := by
  have lo : i < 1824 := by omega
  refine ⟨h.saves.keep e d lo hi,h.headers.keep e d lo (by omega) (by omega),
    (collect_eq (d.payload e.stack (k:=1496) lo (by decide) (by omega))).trans h.result.key,
    (collect_eq (d.payload e.stack (k:=1552) lo (by decide) (by omega))).trans h.result.message,?_,
    fun _ a b => (d.outside e.stack (by omega) lo a).trans (h.result.frame _ a b)⟩
  intro q hq
  have hit := hq
  rw [digestLength] at hit
  rw [d.outside e.stack (by omega) lo (digestRange e.buffers hit).1]
  exact h.result.digest q hq

def reloadLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+179,8,[(.read,spot s 1440+304,8)]⟩,⟨base+187,8,[(.read,spot s 1440+312,8)]⟩,
   ⟨base+195,2,[]⟩,⟨base+205,12,[(.write,spot s 1584,8)]⟩]

structure Scratch (base : Val) (s t : Cpu) : Prop extends AfterCopy base s t 217 where
  size : t.mem.readSize .q (spot s 1584) = 160

theorem reload (e : Entry os base s) (h : AfterCopy base s t 179) :
    ∃ u, Path base t (reloadLog base s) u ∧ Scratch base s u := by
  have code := h.data.code e
  have pc179 : t.rip = base+179 := h.pc
  have p179 := single179 (s:=t) code pc179 h.live
  let z187 := op179 t
  have pc187 : z187.rip = base+187 := by
    change t.rip+8 = _
    rw [pc179,BitVec.add_assoc];rfl
  have p187 := single187 (s:=z187) code pc187 h.live
  let z195 := op187 z187
  have pc195 : z195.rip = base+195 := by
    change z187.rip+8 = _
    rw [pc187,BitVec.add_assoc];rfl
  have pc205 : z195.rip+2#64+8#64 = base+205 := by
    rw [pc195,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p195 := single195 (s:=z195) code pc195 h.live (by rw [pc205];exact e.codeValid 205 (by decide))
  let z205 := op195 z195
  have p205 := single205 (s:=z205) code pc205 h.live
  have a : z205.regs.rsp+144 = spot s 1584 := by
    change t.regs.rsp+144 = _
    rw [h.sp]
    exact plus _ 1440 144
  have b : z187.regs.rsp = spot s 1440 := h.sp
  rw [h.sp] at p179
  rw [b] at p187
  rw [a] at p205
  have d := stored z205.mem s e 160 (i:=1584) (by decide)
  rw [← a] at d
  have pc217 : z205.rip+12 = base+217 := by
    change z195.rip+2#64+8#64+12 = _
    rw [pc205,BitVec.add_assoc];rfl
  refine ⟨op205 z205,p179.trans (p187.trans (p195.trans p205)),
    ⟨pc217,h.live,h.df,h.sp,h.dst,h.data.keep e d (by decide) (by decide)⟩,?_⟩
  change (z205.mem.writeSize .q (z205.regs.rsp+144) 160).readSize .q (spot s 1584) = _
  rw [a,read_write_word]

end Quic.FinishedMac.X86_64
