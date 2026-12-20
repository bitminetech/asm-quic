import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64NewFlags

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

theorem one_seqz {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (acc : Address) (has : HasWord s src acc)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) =
      .ITYPE (1,r (BitVec.ofNat 5 src),r (BitVec.ofNat 5 dst),.SLTIU)) :
    let t := regStep load.actualEntry off s dst (if acc = 0#64 then 1#64 else 0#64)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (.inl allow)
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


def compareEndLog (b : Buffers) : List Event :=
  [⟨address b.entry 858,fetchWidth (address b.entry 858) 858,[]⟩,
   ⟨address b.entry 862,fetchWidth (address b.entry 862) 862,[]⟩,
   ⟨address b.entry 866,fetchWidth (address b.entry 866) 866,[]⟩]

theorem compareEndScope (e : Loaded l a) : Scoped .linuxRV a.b (compareEndLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 858)
    (by change 858 + _ ≤ 1040;have := (fw 858).2;omega) (fw 858).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 862)
    (by change 862 + _ ≤ 1040;have := (fw 862).2;omega) (fw 862).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 866)
    (by change 866 + _ ≤ 1040;have := (fw 866).2;omega) (fw 866).1 noAccess) ?_
  exact .empty

theorem compareEnd (e : Loaded l a) (src : CreditAt l a s q 858 (allowance a.b.q q))
    (prior : Prior a.b.q q) (zero : HasWord s 11 0) :
    ∃ t, Path engine .linuxRV a.b (compareEndLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q 870 (allowance a.b.q q) ∧
      HasWord t 11 (finWord (decide (q.sent + allowance a.b.q q = a.b.q.queue.written))) := by
  have h := src.active
  obtain ⟨x,hx,sent⟩ := src.sent
  obtain ⟨y,hy,count⟩ := src.bytesLeft
  obtain ⟨z,hz,last⟩ := src.last
  have sum := creditEnd e.geometry prior sent count
  obtain ⟨add,ha⟩ := one_add e h.atSite (lhs := 6) (rhs := 12) (dst := 28) (by decide +kernel)
    (inst858 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x y hx hy rfl
  obtain ⟨sub,hs⟩ := one_sub e ha (lhs := 28) (rhs := 7) (dst := 28) (by decide +kernel)
    (inst862 _ (e.controls _ ha.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (x+y) z
    (word_set (validReg _ (by decide)) _) (hz.regKeep (by decide)) rfl
  obtain ⟨setz,ht⟩ := one_seqz e hs (src := 28) (dst := 11) (by decide +kernel)
    (inst866 _ (e.controls _ hs.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (x+y-z) (word_set (validReg _ (by decide)) _) rfl
  rw [compareEndLog,e.located.entry]
  refine ⟨_,(add.path.append sub.path).append setz.path,rfl,⟨((h.regNext ha (by decide)).regNext hs
    (by decide)).regNext ht (by decide),⟨x,?_,sent⟩,⟨z,?_,last⟩,⟨y,?_,count⟩⟩,?_⟩
  · exact ((hx.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((hz.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((hy.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · have eq : x+y-z = 0 ↔ q.sent + allowance a.b.q q = a.b.q.queue.written := by
      rw [← sum,← last,BitVec.toNat_inj]
      bv_omega
    have res : finWord (decide (q.sent + allowance a.b.q q = a.b.q.queue.written)) =
        (if x+y-z = 0 then 1 else 0) := by simp only [eq,finWord,decide_eq_true_eq]
    rw [res]
    exact word_set (validReg 11 (by decide)) _

end Quic.StreamOut.RISCV64
