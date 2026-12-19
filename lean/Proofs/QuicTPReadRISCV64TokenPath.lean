import Proofs.QuicTPReadRISCV64TokenRound

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

theorem andi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ANDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v &&& sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

def tokenTest12Log (b : Buffers) : List Event :=
  [⟨address b.entry 642,fetchWidth (address b.entry 642) 642,[]⟩,
   ⟨address b.entry 646,fetchWidth (address b.entry 646) 646,[]⟩,
   ⟨address b.entry 648,fetchWidth (address b.entry 648) 648,[]⟩]

theorem tokenTest12Scope (e : Loaded l a) : Scoped .linuxRV a.b (tokenTest12Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 642)
    (by change 642 + _ ≤ 1088;have := (fw 642).2;omega) (fw 642).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 646)
    (by change 646 + _ ≤ 1088;have := (fw 646).2;omega) (fw 646).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by change 648 + _ ≤ 1088;have := (fw 648).2;omega) (fw 648).1 noAccess) ?_
  exact .empty


theorem tokenTest12 (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 642 cur wire q 2)
    (dst : HasWord s 10 (tokenBase .linuxRV a.b)) (src : HasWord s 11 cur) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((tokenTest12Log a.b).map Observation.step) s t ∧
      MarkedAt l a t (if tokenMask .linuxRV a.b cur ≠ 0 then 660 else 650) cur wire q 2 ∧
      HasWord t 10 (tokenBase .linuxRV a.b) ∧ HasWord t 11 cur ∧ HasWord t 24 last ∧
      bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_or e h.pc (lhs := 10) (rhs := 11) (dst := 12) (by decide +kernel)
    (tokenMoveDecode6 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ dst src rfl
  let u := regStep l.actualEntry 642 s 12 (tokenBase .linuxRV a.b ||| cur)
  change At (a := a) l u 646 at p1
  have bits : HasWord u 12 (tokenBase .linuxRV a.b ||| cur) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 12) (dst := 12) (by decide +kernel)
    (tokenMoveDecode7 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ bits 7 rfl
  let w := regStep l.actualEntry 646 u 12 (tokenMask .linuxRV a.b cur)
  change At (a := a) l w 648 at p2
  have mask : HasWord w 12 (tokenMask .linuxRV a.b cur) := word_set (validReg _ (by decide)) _
  have mark : MarkedAt l a w 648 cur wire q 2 := by
    refine ⟨p2,?_,?_,?_,?_,?_,h.mem⟩
    all_goals apply HasWord.regKeep _ (by decide);apply HasWord.regKeep _ (by decide)
    all_goals first | exact h.sp | exact h.conn | exact h.cursor | exact h.stop | exact h.seen
  have targetPtr : HasWord w 10 (tokenBase .linuxRV a.b) := (dst.regKeep (by decide)).regKeep (by decide)
  have data : HasWord w 11 cur := (src.regKeep (by decide)).regKeep (by decide)
  have stop : HasWord w 24 last := (finish.regKeep (by decide)).regKeep (by decide)
  have branch := one_branch e p2 (lhs := 12) (rhs := 0) (target := 660) (by decide +kernel)
    (tokenMoveDecode8 w (e.controls _ p2.frame).2.1) .ne 12 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) mask (by simp [HasWord]) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 642) 642 s,observe (address l.actualEntry 646) 646 u,
      observe (address l.actualEntry 648) 648 w] = tokenTest12Log a.b := by
    rw [← e.located.entry];rfl
  have path := (r0.path.append r1.path).append branch.1.path
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (tokenTest12Scope e)
  have flag : Quic.HeapFree.RISCV64.Condition.holds .ne (tokenMask .linuxRV a.b cur) 0 =
      decide (tokenMask .linuxRV a.b cur ≠ 0) := rfl
  rw [flag] at branch run
  by_cases nz : tokenMask .linuxRV a.b cur ≠ 0
  · simp only [decide_eq_true_eq,if_pos nz] at branch run ⊢
    exact ⟨_,run,mark.jump branch.2,targetPtr.jump,data.jump,stop.jump,rfl⟩
  · simp only [decide_eq_true_eq,if_neg nz] at branch run ⊢
    exact ⟨_,run,mark.skip branch.2,targetPtr.skip,data.skip,stop.skip,rfl⟩

def tokenTest13Log (b : Buffers) : List Event :=
  [⟨address b.entry 662,fetchWidth (address b.entry 662) 662,[]⟩,
   ⟨address b.entry 666,fetchWidth (address b.entry 666) 666,[]⟩,
   ⟨address b.entry 668,fetchWidth (address b.entry 668) 668,[]⟩]

theorem tokenTest13Scope (e : Loaded l a) : Scoped .linuxRV a.b (tokenTest13Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 662)
    (by change 662 + _ ≤ 1088;have := (fw 662).2;omega) (fw 662).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 666)
    (by change 666 + _ ≤ 1088;have := (fw 666).2;omega) (fw 666).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 668)
    (by change 668 + _ ≤ 1088;have := (fw 668).2;omega) (fw 668).1 noAccess) ?_
  exact .empty


theorem tokenTest13 (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 662 cur wire q 2)
    (dst : HasWord s 10 (tokenBase .linuxRV a.b)) (src : HasWord s 11 cur) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((tokenTest13Log a.b).map Observation.step) s t ∧
      MarkedAt l a t (if tokenMask .linuxRV a.b cur ≠ 0 then 688 else 670) cur wire q 2 ∧
      HasWord t 10 (tokenBase .linuxRV a.b) ∧ HasWord t 11 cur ∧ HasWord t 24 last ∧
      bytes a t = bytes a s ∧ (HasWord s 12 16 → HasWord t 12 16) := by
  obtain ⟨r0,p1⟩ := one_or e h.pc (lhs := 10) (rhs := 11) (dst := 13) (by decide +kernel)
    (tokenMoveDecode13 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ dst src rfl
  let u := regStep l.actualEntry 662 s 13 (tokenBase .linuxRV a.b ||| cur)
  change At (a := a) l u 666 at p1
  have bits : HasWord u 13 (tokenBase .linuxRV a.b ||| cur) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 13) (dst := 13) (by decide +kernel)
    (tokenMoveDecode14 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ bits 7 rfl
  let w := regStep l.actualEntry 666 u 13 (tokenMask .linuxRV a.b cur)
  change At (a := a) l w 668 at p2
  have mask : HasWord w 13 (tokenMask .linuxRV a.b cur) := word_set (validReg _ (by decide)) _
  have mark : MarkedAt l a w 668 cur wire q 2 := by
    refine ⟨p2,?_,?_,?_,?_,?_,h.mem⟩
    all_goals apply HasWord.regKeep _ (by decide);apply HasWord.regKeep _ (by decide)
    all_goals first | exact h.sp | exact h.conn | exact h.cursor | exact h.stop | exact h.seen
  have targetPtr : HasWord w 10 (tokenBase .linuxRV a.b) := (dst.regKeep (by decide)).regKeep (by decide)
  have data : HasWord w 11 cur := (src.regKeep (by decide)).regKeep (by decide)
  have stop : HasWord w 24 last := (finish.regKeep (by decide)).regKeep (by decide)
  have branch := one_branch e p2 (lhs := 13) (rhs := 0) (target := 688) (by decide +kernel)
    (tokenMoveDecode15 w (e.controls _ p2.frame).2.1) .ne 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) mask (by simp [HasWord]) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 662) 662 s,observe (address l.actualEntry 666) 666 u,
      observe (address l.actualEntry 668) 668 w] = tokenTest13Log a.b := by
    rw [← e.located.entry];rfl
  have path := (r0.path.append r1.path).append branch.1.path
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (tokenTest13Scope e)
  have flag : Quic.HeapFree.RISCV64.Condition.holds .ne (tokenMask .linuxRV a.b cur) 0 =
      decide (tokenMask .linuxRV a.b cur ≠ 0) := rfl
  rw [flag] at branch run
  by_cases nz : tokenMask .linuxRV a.b cur ≠ 0
  · simp only [decide_eq_true_eq,if_pos nz] at branch run ⊢
    exact ⟨_,run,mark.jump branch.2,targetPtr.jump,data.jump,stop.jump,rfl,
      fun z => ((z.regKeep (by decide)).regKeep (by decide)).jump⟩
  · simp only [decide_eq_true_eq,if_neg nz] at branch run ⊢
    exact ⟨_,run,mark.skip branch.2,targetPtr.skip,data.skip,stop.skip,rfl,
      fun z => ((z.regKeep (by decide)).regKeep (by decide)).skip⟩

end Quic.TPRead.RISCV64
