import Proofs.QuicDerTimeRISCV64Centuries

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

theorem one_seqz {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (acc : Address) (has : HasWord s src acc)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .ITYPE (1,r (BitVec.ofNat 5 src),r (BitVec.ofNat 5 dst),.SLTIU)) :
    let t := regStep load.actualEntry off s dst (if acc = 0#64 then 1#64 else 0#64)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (.inl allow)
  unfold executeLeaf
  rw [encoding]
  have ra := stage_reads load.actualEntry off src _ known has
  have comparison : zero_extend (m := 64) (bool_to_bit (zopz0zI_u acc 1)) =
      (if acc = 0 then 1 else 0) := by
    by_cases zero : acc = 0
    · subst acc
      decide +kernel
    · have bits : acc.toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
      have large : ¬ (acc.toNat < 1) := by omega
      have off : zopz0zI_u acc 1 = false := by
        unfold zopz0zI_u
        rw [Bool.eq_false_iff]
        change decide (Int.ofNat acc.toNat < 1) ≠ true
        intro equal
        have impossible : Int.ofNat acc.toNat < Int.ofNat 1 := of_decide_eq_true equal
        exact large (Int.ofNat_lt.mp impossible)
      rw [if_neg zero, off]
      rfl
  simp only [execute_ITYPE, run_bind, ra, run_pure]
  rw [show sign_extend (m := 64) (1 : BitVec 12) = (1 : Address) by decide +kernel,comparison]
  erw [xregWrite _ dst writes _]
  rfl

def leapLog (b : Buffers) : List Event :=
  [⟨b.entry + 256,4,[]⟩,
   ⟨b.entry + 260,4,[]⟩,
   ⟨b.entry + 264,4,[]⟩]

theorem leapDays (e : Loaded load a) (c : Selected a s n 256)
    (feb : value a.input n 1 = 2#64) :
    ∃ t, Runs a (leapLog a.b) s t ∧ Limited a t n 266 := by
  have eq : (if (selectYear (yearWord a.input n) &&& 3#64) = 0#64 then 1#64 else 0#64) + 28 =
      dayWord a.input n := by
    unfold dayWord
    rw [feb]
    exact february _
  have h := c.fields.live
  have p84 : At (a := a) load s 256 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs84 : HasWord s 7 ((selectYear (yearWord a.input n))) := c.selected
  obtain ⟨r84,p85⟩ := one_andi e p84 (by decide) (src := 7) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs84 (3) rfl
  let u85 := regStep load.actualEntry 256 s 7 ((selectYear (yearWord a.input n)) &&& 3#64)
  change At (a := a) load u85 260 at p85
  have lhs85 : HasWord u85 7 ((selectYear (yearWord a.input n)) &&& 3#64) := word_set (n := 7) (validReg _ (by decide)) _
  obtain ⟨r85,p86⟩ := one_seqz e p85 (by decide) (src := 7) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs85 rfl
  let u86 := regStep load.actualEntry 260 u85 5 (if (selectYear (yearWord a.input n)) &&& 3#64 = 0#64 then 1#64 else 0#64)
  change At (a := a) load u86 264 at p86
  have lhs86 : HasWord u86 5 (if (selectYear (yearWord a.input n)) &&& 3#64 = 0#64 then 1#64 else 0#64) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r86,p87⟩ := one_addi e p86 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs86 (28) rfl
  rw [show sign_extend (m := 64) (28 : BitVec 12) = 28 by rfl,eq] at r86 p87
  let u87 := regStep load.actualEntry 264 u86 5 (dayWord a.input n)
  change At (a := a) load u87 266 at p87
  have path := r84.append (r85.append (r86))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u87,?_,⟨⟨?_,h.frame.mem p87.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_ ,?_ ,?_ ,?_ ⟩
  · unfold leapLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p87.pc
  · exact (((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.year).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.month).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 5) (validReg _ (by decide)) _

theorem leapScope (e : Loaded load a) :
    Scoped .linuxRV a.b (leapLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
