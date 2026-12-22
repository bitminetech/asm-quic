import Proofs.QuicInitialDeriveARM64Reload

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


theorem saltKept (e : Entry os base s) (d : Changed s i n m l)
    (hi : i < 1904) (sep : i+n ≤ 1504 ∨ 1552 ≤ i)
    (h : Staged (m.read64) m.read8 (spot s 1504) salt) :
    Staged (l.read64) l.read8 (spot s 1504) salt := by
  apply h.keep
  · intro j hj
    unfold spot
    rw [plus]
    exact wordKept e d hi (by omega) (by omega)
  · intro j hj
    change j < 20 at hj
    unfold spot
    rw [plus]
    exact d.delta.kept e.stack hi (by omega) (by omega)

def cidHeaderLog (base : Address) (s : State) : List Event :=
  [⟨base+180,4,[(.write,work s+64,8)]⟩,⟨base+184,4,[]⟩,⟨base+188,4,[]⟩,
   ⟨base+192,4,[]⟩,⟨base+196,4,[]⟩,⟨base+200,4,[(.write,work s+48,8)]⟩,
   ⟨base+204,4,[]⟩,⟨base+208,4,[(.write,work s+56,8)]⟩]

theorem cidHeader (e : Entry os base s) (h : At base s t 180)
    (saltAt : Staged t.mem.read64 t.mem.read8 (spot s 1504) salt) :
    ∃ u, Path (win os) base t (cidHeaderLog base s) u ∧ At base s u 212 ∧
      Staged u.mem.read64 u.mem.read8 (spot s 1504) salt ∧
      Header u.mem.read64 (spot s 1552) (count s) := by
  let z45 := t
  have pc45 : z45.pc = base+180 := h.pc
  have sp := h.sp
  have f8 := h.fixed
  have sp45 : z45.sp = work s := sp
  have a45 : z45.sp+64 = spot s 1568 := by
    rw [sp45];exact workAdd s 64
  have g45 : z45.mem.canWrite (z45.sp+64) 8 = true := by
    rw [a45];exact f8.permit e (by decide)
  have p45 := one (s:=z45) (k:=45) (f8.code e) (by decide) pc45 h.live (dec45 (win os))
    (op45_eq _ z45 (workAlign e sp45) g45)
  change Path (win os) base z45 [⟨base+180,4,[(.write,z45.sp+64,8)]⟩] _ at p45
  rw [sp45] at p45
  let z46 := op45 z45
  have pc46 : z46.pc = base+184 := by
    change z45.pc+4 = _
    rw [pc45,BitVec.add_assoc];rfl
  have mem46 : z46.mem = t.mem.write64 (spot s 1568) (reg t 21) := by
    rw [← a45];rfl
  have d46 : Changed s 1568 8 t.mem z46.mem := by
    rw [mem46];exact stored e _ _ (by decide)
  have f46 : Local s z46.mem := f8.next e d46 (by decide) (by decide) (by decide)
  have p46 := one (s:=z46) (k:=46) (f46.code e) (by decide) pc46 h.live (dec46 (win os))
    (op46_eq _ z46)
  let z47 := op46 z46
  have pc47 : z47.pc = base+188 := by
    change z46.pc+4 = _
    rw [pc46,BitVec.add_assoc];rfl
  have p47 := one (s:=z47) (k:=47) (f46.code e) (by decide) pc47 h.live (dec47 (win os))
    (op47_eq _ z47)
  let z48 := op47 z47
  have pc48 : z48.pc = base+192 := by
    change z47.pc+4 = _
    rw [pc47,BitVec.add_assoc];rfl
  have p48 := one (s:=z48) (k:=48) (f46.code e) (by decide) pc48 h.live (dec48 (win os))
    (op48_eq _ z48)
  let z49 := op48 z48
  have pc49 : z49.pc = base+196 := by
    change z48.pc+4 = _
    rw [pc48,BitVec.add_assoc];rfl
  have p49 := one (s:=z49) (k:=49) (f46.code e) (by decide) pc49 h.live (dec49 (win os))
    (op49_eq _ z49)
  let z50 := op49 z49
  have pc50 : z50.pc = base+200 := by
    change z49.pc+4 = _
    rw [pc49,BitVec.add_assoc];rfl
  have sp50 : z50.sp = work s := sp
  have a50 : z50.sp+48 = spot s 1552 := by
    rw [sp50];exact workAdd s 48
  have g50 : z50.mem.canWrite (z50.sp+48) 8 = true := by
    rw [a50];exact f46.permit e (by decide)
  have p50 := one (s:=z50) (k:=50) (f46.code e) (by decide) pc50 h.live (dec50 (win os))
    (op50_eq _ z50 (workAlign e sp50) g50)
  change Path (win os) base z50 [⟨base+200,4,[(.write,z50.sp+48,8)]⟩] _ at p50
  rw [sp50] at p50
  let z51 := op50 z50
  have pc51 : z51.pc = base+204 := by
    change z50.pc+4 = _
    rw [pc50,BitVec.add_assoc];rfl
  have mem51 : z51.mem = z46.mem.write64 (spot s 1552) (48) := by
    have value : reg z50 17 = 48 := by
      simp (config := {decide := true}) [State.readReg64,z50,z49,z48,z47,op49,op48,op47,op46,reg,Quic.HeapFree.ARM64.reg,RegFile.read,RegFile.write]
    change z50.mem.write64 (z50.sp+48) (reg z50 17) = _
    rw [a50,value];rfl
  have d51 : Changed s 1552 8 z46.mem z51.mem := by
    rw [mem51];exact stored e _ _ (by decide)
  have f51 : Local s z51.mem := f46.next e d51 (by decide) (by decide) (by decide)
  have p51 := one (s:=z51) (k:=51) (f51.code e) (by decide) pc51 h.live (dec51 (win os))
    (op51_eq _ z51)
  let z52 := op51 z51
  have pc52 : z52.pc = base+208 := by
    change z51.pc+4 = _
    rw [pc51,BitVec.add_assoc];rfl
  have sp52 : z52.sp = work s := sp
  have a52 : z52.sp+56 = spot s 1560 := by
    rw [sp52];exact workAdd s 56
  have g52 : z52.mem.canWrite (z52.sp+56) 8 = true := by
    rw [a52];exact f51.permit e (by decide)
  have p52 := one (s:=z52) (k:=52) (f51.code e) (by decide) pc52 h.live (dec52 (win os))
    (op52_eq _ z52 (workAlign e sp52) g52)
  change Path (win os) base z52 [⟨base+208,4,[(.write,z52.sp+56,8)]⟩] _ at p52
  rw [sp52] at p52
  let z53 := op52 z52
  have pc53 : z53.pc = base+212 := by
    change z52.pc+4 = _
    rw [pc52,BitVec.add_assoc];rfl
  have mem53 : z53.mem = z51.mem.write64 (spot s 1560) (24) := by
    rw [← a52];rfl
  have d53 : Changed s 1560 8 z51.mem z53.mem := by
    rw [mem53];exact stored e _ _ (by decide)
  have f53 : Local s z53.mem := f51.next e d53 (by decide) (by decide) (by decide)
  refine ⟨z53,p45.trans (p46.trans (p47.trans (p48.trans (p49.trans (p50.trans (p51.trans p52)))))),
    ⟨pc53,h.live,sp,h.size,h.dst,h.cid,f53⟩,?_,?_,?_,?_⟩
  · exact saltKept e d53 (by decide) (by decide) (saltKept e d51 (by decide) (by decide)
      (saltKept e d46 (by decide) (by decide) saltAt))
  · rw [wordKept e d53 (by decide) (by decide) (by decide),mem51,word_roundtrip]
  · rw [show atByte (spot s 1552) 8 = spot s 1560 from plus _ _ _,mem53,word_roundtrip]
  · rw [show atByte (spot s 1552) 16 = spot s 1568 from plus _ _ _]
    rw [wordKept e d53 (by decide) (by decide) (by decide)]
    rw [wordKept e d51 (by decide) (by decide) (by decide),mem46,word_roundtrip,h.size,count,BitVec.ofNat_toNat]
    simp

end Quic.InitialDerive.ARM64
