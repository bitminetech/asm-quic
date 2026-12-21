import Proofs.QuicFrameAckRISCV64PairLease

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Vget (relativeAddress)
open Quic.TPRead (Stores)
open PairCall (stack output)
open Quic.V2.RISCV64 (Guest Grants slot outAt savePhys)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {wire : Wire}
  {i n : Nat} {v : Address}

open Quic.V2.RISCV64 (saveState savePC saveOffset saveSlot saveRegister frameStack afterSave afterAllocation)

def pairSaveState (a : Invocation) (s : RAMMachine) (i : Nat) :=
  let g := pairGuest a s
  saveState s g.base g.stack (savePhys g) (pairSaved s) i

theorem pairPatch (e : Loaded l a) (f : CallFrame a t) (s : RAMMachine) (hi : i < 20) (w : Address) :
    CallFrame a (patchWord t (savePhys (pairGuest a s) i) w) := by
  let p := slot (pairGuest a s) (8 * i)
  have ok := pairWord (s := s) (v := p) e.geometry (.inl ⟨i,hi,rfl⟩)
  have rr : RetainsRAM t (patchWord t (savePhys (pairGuest a s) i) w) :=
    RetainsRAM.patchList t _ _ (fun j => (w >>> (8 * j)).setWidth 8)
  refine ⟨f.regs,?_,f.retains.trans rr,f.present⟩
  intro j fixed
  apply (f.ram j fixed).trans
  symm
  apply patchWord_outside
  intro k hk eq
  change j = (a.physical p + BitVec.ofNat 64 k).toNat at eq
  rw [← e.writeLinear p 8 ok k hk] at eq
  exact e.writesApart p 8 ok k hk (eq ▸ fixed)

theorem pairSaves (e : Loaded l a) (f : CallFrame a s) (hi : i ≤ 13) :
    CallFrame a (pairSaveState a s i) := by
  induction i with
  | zero =>
    rw [pairSaveState]
    dsimp only [saveState,afterAllocation]
    exact ((f.next _).update .x2 _ (.inl (.inr (by simp)))).pc _
  | succ i ih =>
    change CallFrame a (afterSave (pairSaveState a s i) _ (savePhys (pairGuest a s) i) _)
    exact (pairPatch e ((ih (by omega)).next _) s (by omega) _).pc _

theorem pairSaveReg (a : Invocation) (s : RAMMachine) (i : Nat) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pairSaveState a s i).regs.get? r = s.regs.get? r := by
  unfold pairSaveState
  dsimp only
  induction i with
  | zero =>
    rw [saveState,afterAllocation,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ sp,read_put_other _ _ _ _ next]
  | succ i ih =>
    rw [saveState,afterSave,read_put_other _ _ _ _ pc]
    exact (read_put_other _ _ _ _ next).trans ih

theorem pairSaveRead (e : Loaded l a) (h : PairReady a s wire) (j : Fin 13) (pc : Address) :
    let q := put (pairSaveState a s j.val) .nextPC pc
    (rX_bits (.Regidx (saveRegister j))).run q = .ok (pairSaved s j.val) q := by
  intro q
  have original := h.original e j
  have same (r : Register) (pc' : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
      q.regs.get? r = s.regs.get? r :=
    (read_put_other _ _ _ _ next).trans (pairSaveReg _ _ _ _ pc' next sp)
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact xregRead q 1 (by unfold ValidReg;decide) (pairSaved s 0) ((same .x1 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 8 (by unfold ValidReg;decide) (pairSaved s 1) ((same .x8 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 9 (by unfold ValidReg;decide) (pairSaved s 2) ((same .x9 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 18 (by unfold ValidReg;decide) (pairSaved s 3) ((same .x18 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 19 (by unfold ValidReg;decide) (pairSaved s 4) ((same .x19 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 20 (by unfold ValidReg;decide) (pairSaved s 5) ((same .x20 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 21 (by unfold ValidReg;decide) (pairSaved s 6) ((same .x21 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 22 (by unfold ValidReg;decide) (pairSaved s 7) ((same .x22 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 23 (by unfold ValidReg;decide) (pairSaved s 8) ((same .x23 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 24 (by unfold ValidReg;decide) (pairSaved s 9) ((same .x24 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 25 (by unfold ValidReg;decide) (pairSaved s 10) ((same .x25 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 26 (by unfold ValidReg;decide) (pairSaved s 11) ((same .x26 (by decide) (by decide) (by decide)).trans original)
  · exact xregRead q 27 (by unfold ValidReg;decide) (pairSaved s 12) ((same .x27 (by decide) (by decide) (by decide)).trans original)

theorem pairSaveChain (e : Loaded l a) (d : PairGrant l a) (h : PairReady a s wire) :
    let g := pairGuest a s
    V2.RISCV64.SaveChainEntry s g.base g.stack (savePhys g) g.saved := by
  let g := pairGuest a s
  have live := e.live _ h.frame.platform
  have aligned := pairAligned e s 0
  simp [relativeAddress] at aligned
  refine ⟨word_seen h.sp (by decide),by rw [pairBase e];exact h.pc,aligned,
    live.2.2.2.2.1,live.2.2.2.2.2,⟨pairMap a s,?_⟩,?_⟩
  · simpa [relativeAddress] using pairFetch e d s h.frame.platform 0 (by decide)
  intro j
  have f := pairSaves e h.frame (i := j.val) (by omega)
  have ctrl := e.live _ f.platform
  have ok := pairWord (s := s) (v := slot g (8 * j.val)) e.geometry (.inl ⟨j.val,by omega,rfl⟩)
  have off : 2 * (j.val+1) = 2 + 2 * j.val := by omega
  have even := pairAligned e s (j.val+1)
  have fetch := pairFetch e d s f.platform (j.val+1) (by omega)
  rw [off] at even fetch
  exact ⟨even,ctrl.2.2.2.2.1,ctrl.2.2.2.2.2,⟨_,fetch⟩,pairSaveRead e h j _,ok.2.1,
    e.words _ (f.next _).platform _ ok⟩

end Quic.FrameAck.RISCV64
