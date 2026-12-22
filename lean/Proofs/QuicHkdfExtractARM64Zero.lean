import Proofs.QuicHkdfExtractARM64Init
import Proofs.QuicHkdfExtractARM64Leaf

namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



def Cleared (s : State) (m : Memory) (k : Nat) :=
  ∀ i < 32, m.read8 (atByte (spot s k) i) = 0

theorem Cleared.keep (e : Entry os base s) (h : Cleared s m k)
    (d : Delta (bottom s) i n m.read8 l.read8) (lo : i < 1200) (hi : k+32 ≤ 1200)
    (sep : i+n ≤ k ∨ k+32 ≤ i) : Cleared s l k :=
  fun q hq => (d.payload e.stack lo hi sep q hq).trans (h q hq)

def clearLog28 (base : Address) (s : State) : List Event :=
  [⟨base+112,4,[]⟩,
   ⟨base+116,4,[]⟩,
   ⟨base+120,4,[(.write,work s+368,8)]⟩,
   ⟨base+124,4,[]⟩,
   ⟨base+128,4,[]⟩]

theorem clear28 (e : Entry os base s) (h : At base s t 112) (hd : Headers s t.mem) :
    ∃ v u, Path (win os) base t (clearLog28 base s) v ∧
      Quic.Zero.ARM64.Executes (zeroPC base) (zeroLog base s 840) v u ∧
      At base s u 132 ∧ Headers s u.mem ∧ Cleared s u.mem 840 := by
  let z28 := t
  have pc28 : z28.pc = base+112 := h.pc
  have sp := h.sp
  have f28 := h.fixed
  have p28 := one (s:=z28) (k:=28) (f28.code e) (by decide) pc28 h.live (dec28 (win os))
    (op28_eq _ z28)
  let z29 := op28 z28
  have pc29 : z29.pc = base+116 := by
    change z28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=z29) (k:=29) (f28.code e) (by decide) pc29 h.live (dec29 (win os))
    (op29_eq _ z29)
  let z30 := op29 z29
  have pc30 : z30.pc = base+120 := by
    change z29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have sp30 : z30.sp = work s := sp
  have a30 : z30.sp+368 = spot s 1184 := by
    rw [sp30];exact workAdd s 368
  have g30 : z30.mem.canWrite (z30.sp+368) 8 = true := by
    rw [a30];exact f28.permit e (by decide)
  have p30 := one (s:=z30) (k:=30) (f28.code e) (by decide) pc30 h.live (dec30 (win os))
    (op30_eq _ z30 (workAlign e sp30) g30)
  change Path (win os) base z30 [⟨base+120,4,[(.write,z30.sp+368,8)]⟩] _ at p30
  rw [sp30] at p30
  let z31 := op30 z30
  have pc31 : z31.pc = base+124 := by
    change z30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl
  have mem31 : z31.mem = z28.mem.write64 (spot s 1184) (32) := by
    rw [← a30];rfl
  have d31 : Changed s 1184 8 z28.mem z31.mem := by
    rw [mem31];exact stored e _ _ (by decide)
  have f31 : Local s z31.mem := f28.next e d31 (by decide) (by decide) (by decide)
  have p31 := one (s:=z31) (k:=31) (f31.code e) (by decide) pc31 h.live (dec31 (win os))
    (op31_eq _ z31)
  let z32 := op31 z31
  have pc32 : z32.pc = base+128 := by
    change z31.pc+4 = _
    rw [pc31,BitVec.add_assoc];rfl
  have p32 := one (s:=z32) (k:=32) (f31.code e) (by decide) pc32 h.live (dec32 (win os))
    (op32_eq _ z32)
  let z33 := op32 z32
  have leaf : Leaf base s z33 840 132 := by
    refine ⟨h.live,h.sp,h.salt,h.ikm,h.dst,f31,?_,?_,?_,by decide⟩
    · change t.sp + 24 = _
      rw [sp];exact workAdd s 24
    · change z31.mem.read64 _ = _
      rw [mem31,word_roundtrip]
    · change z32.pc+4 = _
      rw [pc32,BitVec.add_assoc];rfl
  have ptr : reg z33 1 = spot s 1184 := by
    change t.sp+368 = _
    rw [sp];exact workAdd s 368
  have pc : z33.pc = zeroPC base := by
    change z32.pc+(-19808) = _
    rw [pc32,BitVec.add_assoc,zeroPC,BitVec.sub_eq_add_neg];rfl
  obtain ⟨u,run,live,delta,clear⟩ := zeroLeaf e leaf pc ptr
  have hd' := hd.keep e d31 (by decide) (by decide) (by decide)
  exact ⟨z33,u,p28.trans (p29.trans (p30.trans (p31.trans (p32)))),run,live,
    hd'.keep e delta (by decide) (by decide) (by decide),
    clear⟩

def clearLog33 (base : Address) (s : State) : List Event :=
  [⟨base+132,4,[]⟩,
   ⟨base+136,4,[]⟩,
   ⟨base+140,4,[(.write,work s+368,8)]⟩,
   ⟨base+144,4,[]⟩,
   ⟨base+148,4,[]⟩]

theorem clear33 (e : Entry os base s) (h : At base s t 132) (hd : Headers s t.mem)
    (first : Cleared s t.mem 840) :
    ∃ v u, Path (win os) base t (clearLog33 base s) v ∧
      Quic.Zero.ARM64.Executes (zeroPC base) (zeroLog base s 896) v u ∧
      At base s u 152 ∧ Headers s u.mem ∧ Cleared s u.mem 840 ∧ Cleared s u.mem 896 := by
  let z33 := t
  have pc33 : z33.pc = base+132 := h.pc
  have sp := h.sp
  have f33 := h.fixed
  have p33 := one (s:=z33) (k:=33) (f33.code e) (by decide) pc33 h.live (dec33 (win os))
    (op33_eq _ z33)
  let z34 := op33 z33
  have pc34 : z34.pc = base+136 := by
    change z33.pc+4 = _
    rw [pc33,BitVec.add_assoc];rfl
  have p34 := one (s:=z34) (k:=34) (f33.code e) (by decide) pc34 h.live (dec34 (win os))
    (op34_eq _ z34)
  let z35 := op34 z34
  have pc35 : z35.pc = base+140 := by
    change z34.pc+4 = _
    rw [pc34,BitVec.add_assoc];rfl
  have sp35 : z35.sp = work s := sp
  have a35 : z35.sp+368 = spot s 1184 := by
    rw [sp35];exact workAdd s 368
  have g35 : z35.mem.canWrite (z35.sp+368) 8 = true := by
    rw [a35];exact f33.permit e (by decide)
  have p35 := one (s:=z35) (k:=35) (f33.code e) (by decide) pc35 h.live (dec35 (win os))
    (op35_eq _ z35 (workAlign e sp35) g35)
  change Path (win os) base z35 [⟨base+140,4,[(.write,z35.sp+368,8)]⟩] _ at p35
  rw [sp35] at p35
  let z36 := op35 z35
  have pc36 : z36.pc = base+144 := by
    change z35.pc+4 = _
    rw [pc35,BitVec.add_assoc];rfl
  have mem36 : z36.mem = z33.mem.write64 (spot s 1184) (32) := by
    rw [← a35];rfl
  have d36 : Changed s 1184 8 z33.mem z36.mem := by
    rw [mem36];exact stored e _ _ (by decide)
  have f36 : Local s z36.mem := f33.next e d36 (by decide) (by decide) (by decide)
  have p36 := one (s:=z36) (k:=36) (f36.code e) (by decide) pc36 h.live (dec36 (win os))
    (op36_eq _ z36)
  let z37 := op36 z36
  have pc37 : z37.pc = base+148 := by
    change z36.pc+4 = _
    rw [pc36,BitVec.add_assoc];rfl
  have p37 := one (s:=z37) (k:=37) (f36.code e) (by decide) pc37 h.live (dec37 (win os))
    (op37_eq _ z37)
  let z38 := op37 z37
  have leaf : Leaf base s z38 896 152 := by
    refine ⟨h.live,h.sp,h.salt,h.ikm,h.dst,f36,?_,?_,?_,by decide⟩
    · change t.sp + 80 = _
      rw [sp];exact workAdd s 80
    · change z36.mem.read64 _ = _
      rw [mem36,word_roundtrip]
    · change z37.pc+4 = _
      rw [pc37,BitVec.add_assoc];rfl
  have ptr : reg z38 1 = spot s 1184 := by
    change t.sp+368 = _
    rw [sp];exact workAdd s 368
  have pc : z38.pc = zeroPC base := by
    change z37.pc+(-19828) = _
    rw [pc37,BitVec.add_assoc,zeroPC,BitVec.sub_eq_add_neg];rfl
  obtain ⟨u,run,live,delta,clear⟩ := zeroLeaf e leaf pc ptr
  have hd' := hd.keep e d36 (by decide) (by decide) (by decide)
  have first' := first.keep e d36.delta (by decide) (by decide) (by decide)
  exact ⟨z38,u,p33.trans (p34.trans (p35.trans (p36.trans (p37)))),run,live,
    hd'.keep e delta (by decide) (by decide) (by decide),
    first'.keep e delta.delta (by decide) (by decide) (by decide),clear⟩

end Quic.HkdfExtract.ARM64
