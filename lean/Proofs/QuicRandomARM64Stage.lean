import Proofs.QuicRandomARM64Restore
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



open Quic.TPWrite.ARM64.Access (Retained keep store64)
open Quic.MessageHash.ARM64 (writable)
variable {z : State} {m : Memory} {i j k n off : Nat} {v : Address}

def packed (s z : State) (j : Nat) := packedWord z.mem.read64 (key s) j

def Placed (s z : State) (m : Memory) (n : Nat) :=
  ∀ i < n, m.read64 (slotAddr (buf s) i) = packed s z i

structure Staged (s z : State) (m : Memory) (n : Nat) : Prop where
  rights : Retained s.mem m
  frame : ∀ p, (∀ i < 64, p ≠ offset (buf s) i) → m.cells p = z.mem.cells p
  words : Placed s z m n

theorem Staged.push (h : Staged s z m i) (hi : i < 8) (eq : v = packed s z i) :
    Staged s z (m.write64 (slotAddr (buf s) i) v) (i+1) := by
  refine ⟨store64 h.rights,?_,?_⟩
  · intro p sep
    refine Eq.trans (write64_outside _ _ _ _ ?_) (h.frame _ sep)
    intro k hk same
    apply sep (8*i+k) (by omega)
    exact same.trans (plus _ _ _)
  · intro j hj
    by_cases hit : j = i
    · subst j; exact (word_roundtrip _ _ _).trans eq
    exact (slot_read_after_other_write m (buf s) j i v hit (by omega) (by omega)).trans (h.words j (by omega))

theorem Staged.outside (h : Staged s z m i) (e : Entry base delta s) (hp : protectedAt s p) :
    m.cells p = z.mem.cells p := by
  apply h.frame
  rintro k hk rfl
  have lo := e.room
  unfold protectedAt free at hp
  rw [offsetNat _ _ (by rw [bufNat e];omega),bufNat e] at hp
  omega

theorem Staged.stable (h : Staged s z m i) (e : Entry base delta s) (prev : Stable s z.mem) :
    Stable s m :=
  ⟨h.rights,fun _ hp hc hd => (h.outside e hp).trans (prev.frame _ hp hc hd)⟩

theorem Staged.source (h : Staged s z m i) (e : Entry base delta s) (small : j < 5) :
    m.read64 (slotAddr (key s) j) = z.mem.read64 (slotAddr (key s) j) := by
  apply read64_agrees
  intro k hk
  apply h.outside e
  left
  rw [show slotAddr (key s) j + BitVec.ofNat 64 k = offset (key s) (8*j+k) from plus _ _ _]
  have bound := e.keyEnd
  exact (e.keyFree _ (by unfold Native.inside;rw [offsetNat _ _ (by omega)];omega)).1

structure At (s z t : State) (base : Address) (k n : Nat) : Prop where
  pc : t.pc = offset base (4*k)
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  cursor : reg t 20 = reg z 20
  remaining : reg t 21 = reg z 21
  prev : Stable s z.mem
  data : Staged s z t.mem n

theorem At.align (h : At s z t base k n) (e : Entry base delta s) : t.spAligned = true :=
  bufAlign e h.sp

theorem At.next (h : At s z t base k n) : t.pc+4 = offset base (4*(k+1)) := by
  rw [h.pc,show 4*(k+1) = 4*k+4 by omega]
  exact plus base (4*k) 4

theorem At.run {i : Instr} (h : At s z t base k n) (e : Entry base delta s) (fit : k < 66)
    (d : Arm64.decode (words delta)[k]! = some i)
    (step : (wrapper base delta).evalInst i t = u) :
    Path base delta t [observe base k t] u :=
  one ((h.data.stable e h.prev).code e) fit h.pc h.live d step

theorem beginRound (e : Entry base delta s) (h : Head base s off n z) (pos : 0 < n) :
    ∃ t, Path base delta z [⟨base+40,4,[]⟩] t ∧ At s z t base 11 0 := by
  have p := one (s:=z) (k:=10) (h.stable.code e) (by decide) h.pc h.live (dec10 e) (op10_eq _ _)
  have nz : reg z 21 ≠ 0#64 := by
    rw [h.count]
    intro eq
    have bound : n < 2^64 := by have := h.extent;unfold size at *;omega
    have val := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at val
    exact Nat.ne_of_gt pos val
  have eq : op10 z = {z with pc := z.pc+4} := by unfold op10;rw [if_neg (fun eq => nz (beq_iff_eq.mp eq))]
  rw [eq] at p
  refine ⟨_,p,?_,h.live,h.sp,h.keyEq,rfl,rfl,h.stable,h.stable.keep,fun _ _ => rfl,?_⟩
  · change z.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · intro j hj;omega

end Quic.Random.ARM64
