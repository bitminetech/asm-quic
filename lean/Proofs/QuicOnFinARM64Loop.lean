import Proofs.QuicOnFinARM64Copy
namespace Quic.OnFin.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

def stepLog (base sp wire : Address) (i : Nat) : List Event :=
  [⟨base+96,4,[(.read,atByte wire i,1)]⟩,⟨base+100,4,[(.write,atByte (sp+32) i,1)]⟩,
   ⟨base+104,4,[]⟩,⟨base+108,4,[]⟩]

theorem iteration (e : Entry os base s) (r : Ready base s t i) (hi : i < 32)
    (ok : Quic.OnFin.length (pointers base s) = 32) :
    ∃ u, Path base t (stepLog base (work s) (reg s 0) i) u ∧ Ready base s u (i+1) := by
  have pc : t.pc = base+96 := by rw [r.pc,if_pos hi]
  have code := r.clean.stable.code e
  have gr : t.mem.canRead (reg t 0) 1 = true := by
    rw [r.wire]
    exact r.clean.stable.keep.readable _ _ (e.wireRead i (by omega))
  have p := one (s:=t) (k:=24) code (by decide) pc r.live dec24 (op24_eq _ t gr)
  let b := op24 t
  have pb : b.pc = base+100 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have gw : b.mem.canWrite (reg b 9) 1 = true := by
    change t.mem.canWrite (reg t 9) 1 = true
    rw [r.next]
    change t.mem.canWrite (atByte (atByte (work s) 32) i) 1 = true
    rw [plus]
    exact grantW r.clean.stable.keep e (i:=32+i) (by omega)
  have q := one (s:=b) (k:=25) code (by decide) pb r.live dec25 (op25_eq _ b gw)
  let c := op25 b
  have mem : c.mem = copyByte s t i := by
    change t.mem.write8 (reg t 9) (((t.mem.read8 (reg t 0)).setWidth 64).setWidth 8) = _
    rw [r.next,r.wire];simp [copyByte]
  have clean : Clean s c.mem := by rw [mem];exact copyClean e r hi
  have pc' : c.pc = base+104 := by change b.pc+4 = _;rw [pb,BitVec.add_assoc];rfl
  have j := one (s:=c) (k:=26) (clean.stable.code e) (by decide) pc' r.live dec26 (op26_eq _ c)
  let d := op26 c
  have pd : d.pc = base+108 := by change c.pc+4 = _;rw [pc',BitVec.add_assoc];rfl
  have k := one (s:=d) (k:=27) (clean.stable.code e) (by decide) pd r.live dec27 (op27_eq _ d)
  have flag : ConditionHolds .NE d.pstate = decide (i+1 < 32) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg t 10) (~~~1#64) true).2) = _
    rw [equalFlag,r.countLeft]
    apply Bool.eq_iff_iff.mpr
    simp [← BitVec.toNat_inj,Nat.mod_eq_of_lt (show 32-i < 2^64 by omega)] <;> omega
  let u := {d with pc := base+(if i+1 < 32 then 96 else 112)}
  have eq : op27 d = u := by
    by_cases h : i+1 < 32
    · simp only [op27,flag,decide_eq_true h,if_true,u,if_pos h,pd,BitVec.add_assoc];rfl
    · simp only [op27,flag,decide_eq_false h,Bool.false_eq_true,if_false,u,if_neg h,pd,BitVec.add_assoc];rfl
  rw [eq] at k
  have path := p.trans (q.trans (j.trans k))
  change Path base t [⟨base+96,4,[(.read,reg t 0,1)]⟩,⟨base+100,4,[(.write,reg t 9,1)]⟩,
    ⟨base+104,4,[]⟩,⟨base+108,4,[]⟩] u at path
  rw [r.wire,r.next] at path
  refine ⟨u,path,rfl,r.live,r.sp,?_,r.output,?_,?_,clean,?_,?_⟩
  · change reg t 0+1 = _
    rw [r.wire,atByte,atByte,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg t 9+1 = _
    rw [r.next,atByte,atByte,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg t 10-1 = _
    rw [r.countLeft,show 32-i = 32-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · have h := copyMac e r hi
    rw [← mem] at h
    exact h
  · intro n hn
    have h := copied e r hi ok hn
    rw [← mem] at h
    exact h

def copyLog (base sp wire : Address) : Nat → List Event
  | 0 => []
  | i+1 => copyLog base sp wire i ++ stepLog base sp wire i

theorem copyLength (base sp wire : Address) (n : Nat) :
    (copyLog base sp wire n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copyLog,List.length_append,ih];rfl

theorem copyWire (e : Entry os base s) (r : Ready base s t 0)
    (ok : Quic.OnFin.length (pointers base s) = 32) (n : Nat) (le : n ≤ 32) :
    ∃ u, Path base t (copyLog base (work s) (reg s 0) n) u ∧ Ready base s u n := by
  induction n with
  | zero => exact ⟨t,.done _,r⟩
  | succ n ih =>
    obtain ⟨v,path,ready⟩ := ih (by omega)
    obtain ⟨u,last,done⟩ := iteration e ready le ok
    exact ⟨u,path.trans last,done⟩

#print axioms copyWire
end Quic.OnFin.ARM64
