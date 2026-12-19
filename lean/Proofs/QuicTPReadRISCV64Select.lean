import Proofs.QuicTPReadRISCV64SelectSites
import Proofs.QuicTPReadDispatch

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
variable {q : Pending} {id n : Varint}

def selectFrom : Selector → Nat
  | .original => 278
  | .token => 282
  | .migration => 288
  | .preferred => 294
  | .initial => 300
  | .retry => 306

def selectBranch : Selector → Nat
  | .original => 278
  | .token => 284
  | .migration => 290
  | .preferred => 296
  | .initial => 302
  | .retry => 308

def selectNext : Selector → Nat
  | .original => 282
  | .token => 288
  | .migration => 294
  | .preferred => 300
  | .initial => 306
  | .retry => 312

def selectDest : Selector → Nat
  | .original => 544
  | .token => 616
  | .migration => 708
  | .preferred => 714
  | .initial => 724
  | .retry => 788

def selectDelta : Selector → Nat
  | .original => 266
  | .token => 332
  | .migration => 418
  | .preferred => 418
  | .initial => 422
  | .retry => 480

def selectEvent (b : Buffers) (d : Nat) : Event :=
  ⟨address b.entry d,fetchWidth (address b.entry d) d,[]⟩

def selectLog (j : Selector) (b : Buffers) : List Event :=
  (if j = .original then [] else [selectEvent b (selectFrom j)]) ++
    [selectEvent b (selectBranch j)]

theorem selectScope (j : Selector) (e : Loaded l a) : Scoped .linuxRV a.b (selectLog j a.b) := by
  have ok (d : Nat) (fit : d ≤ 308) : Scoped .linuxRV a.b [selectEvent a.b d] := by
    have fw : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
      unfold fetchWidth;split <;> decide
    exact .cons (e.geometry.observed (d := d) (by change d + _ ≤ 1088;omega) fw.1 noAccess) .empty
  apply Scoped.append
  · split
    · exact .empty
    · exact ok _ (by cases j <;> decide)
  · exact ok _ (by cases j <;> decide)


def selectRhs (j : Selector) : Nat := if j = .original then 0 else 5

theorem selectValue (j : Selector) (e : Loaded l a)
    (h : MarkedAt l a s (selectFrom j) cur wire q id.val) (args : Payload a s cur id n) :
    ∃ t, Path engine .linuxRV a.b (if j = .original then [] else [selectEvent a.b (selectFrom j)]) s t ∧
      MarkedAt l a t (selectBranch j) cur wire q id.val ∧ Payload a t cur id n ∧
      HasWord t (selectRhs j) (BitVec.ofNat 64 j.key) := by
  by_cases z : j = .original
  · subst j
    exact ⟨s,.nil s,h,args,rfl⟩
  have dec : (decodeAt (selectFrom j)).run s =
      .ok (.C_LI (BitVec.ofNat 6 j.key,.Regidx 5)) s := by
    have enabled := (e.controls _ h.pc.frame).2.1
    cases j with
    | original => contradiction
    | token => exact selectOpDecode1 s enabled
    | migration => exact selectOpDecode3 s enabled
    | preferred => exact selectOpDecode5 s enabled
    | initial => exact selectOpDecode7 s enabled
    | retry => exact selectOpDecode9 s enabled
  obtain ⟨run,pc⟩ := one_addi e h.pc (src := 0) (dst := 5) (by cases j <;> decide +kernel)
    dec (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl (BitVec.ofNat 12 j.key) (by cases j <;> rfl)
  rw [show (0 : Address) + sign_extend (m := 64) (BitVec.ofNat 12 j.key) = BitVec.ofNat 64 j.key
    by cases j <;> rfl] at run pc
  rw [show selectFrom j + instructionWidth (selectFrom j) = selectBranch j
    by cases j <;> first | contradiction | rfl] at pc
  rw [if_neg z,selectRhs,if_neg z]
  have path := run.path
  rw [show observe (address l.actualEntry (selectFrom j)) (selectFrom j) s =
      selectEvent a.b (selectFrom j) by rw [← e.located.entry];cases j <;> rfl] at path
  exact ⟨_,path,⟨pc,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
    h.cursor.regKeep (by decide),h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩,
    ⟨args.key.regKeep (by decide),args.len.regKeep (by decide),args.finish.regKeep (by decide)⟩,
    word_set (validReg _ (by decide)) _⟩

theorem selectCase (j : Selector) (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s (selectFrom j) cur wire q id.val) (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((selectLog j a.b).map Observation.step) s t ∧
      MarkedAt l a t (if id.val = j.key then selectDest j else selectNext j) cur wire q id.val ∧
      Payload a t cur id n := by
  obtain ⟨u,setup,k,data,rhs⟩ := selectValue j e h args
  have dec : (decodeAt (selectBranch j)).run u = .ok
      (.BTYPE (BitVec.ofNat 13 (selectDelta j),.Regidx (BitVec.ofNat 5 (selectRhs j)),.Regidx 22,.BEQ)) u := by
    have enabled := (e.controls _ k.pc.frame).2.2
    cases j with
    | original => exact selectOpDecode0 u enabled
    | token => exact selectOpDecode2 u enabled
    | migration => exact selectOpDecode4 u enabled
    | preferred => exact selectOpDecode6 u enabled
    | initial => exact selectOpDecode8 u enabled
    | retry => exact selectOpDecode10 u enabled
  have right : ReadableReg (selectRhs j) := by
    unfold selectRhs;split
    · exact .inl rfl
    · exact .inr (validReg _ (by decide))
  have r := one_branch e k.pc (lhs := 22) (rhs := selectRhs j) (target := selectDest j)
    (by cases j <;> decide +kernel) dec .eq (BitVec.ofNat 13 (selectDelta j)) _ _
    (.inr (validReg _ (by decide))) right data.key rhs rfl
    (by unfold address;rw [BitVec.add_assoc];cases j <;> rfl) (by cases j <;> decide)
  have path := setup.append r.1.path
  rw [show observe (address l.actualEntry (selectBranch j)) (selectBranch j) u =
      selectEvent a.b (selectBranch j) by rw [← e.located.entry];cases j <;> rfl] at path
  have run := Route.block (c := c) path (selectScope j e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .eq (BitVec.ofNat 64 id.val)
      (BitVec.ofNat 64 j.key) = decide (id.val = j.key) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Selector.compare]
  rw [cond] at run r
  rw [show selectBranch j + instructionWidth (selectBranch j) = selectNext j
    by cases j <;> rfl] at r
  by_cases hit : id.val = j.key
  · simp only [decide_eq_true_eq,if_pos hit] at r run ⊢
    exact ⟨_,run,⟨r.2,k.sp.jump,k.conn.jump,k.cursor.jump,k.stop.jump,k.seen.jump,k.mem⟩,
      ⟨data.key.jump,data.len.jump,data.finish.jump⟩⟩
  · simp only [decide_eq_true_eq,if_neg hit] at r run ⊢
    exact ⟨_,run,⟨r.2,k.sp.skip,k.conn.skip,k.cursor.skip,k.stop.skip,k.seen.skip,k.mem⟩,
      ⟨data.key.skip,data.len.skip,data.finish.skip⟩⟩

end Quic.TPRead.RISCV64
