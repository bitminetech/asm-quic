import Proofs.QuicCertExtsSource

namespace Quic.CertExts.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m q t orig : Bytes} {x : Input} {n i : Nat}
  {base v : Address} {saved : List Address}

def ChangedWithin (lo hi : Nat) (m q : Bytes) :=
  ∀ j, q j ≠ m j → lo ≤ j ∧ j < hi

theorem ChangedWithin.refl (lo hi : Nat) (m : Bytes) : ChangedWithin lo hi m m :=
  fun _ diff => (diff rfl).elim

theorem ChangedWithin.chain {lo hi : Nat} (a : ChangedWithin lo hi m q)
    (z : ChangedWithin lo hi q t) : ChangedWithin lo hi m t := by
  intro j h
  by_cases diff : t j = q j
  · exact a j (diff ▸ h)
  · exact z j diff

theorem ChangedWithin.store {lo hi atByte width : Nat} (m : Bytes) (value : Nat)
    (left : lo ≤ atByte) (right : atByte + width ≤ hi) :
    ChangedWithin lo hi m ((Write.mk atByte width value).apply m) := by
  intro j h
  unfold Write.apply at h
  dsimp only at h
  split at h <;> first | contradiction | omega

theorem ChangedWithin.word {lo hi : Nat} (h : ChangedWithin lo hi m q)
    (sep : v.toNat+8 ≤ lo ∨ hi ≤ v.toNat) : wordAt q v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  apply Classical.byContradiction
  intro wrong
  have := h _ wrong
  omega

def workStart (p : Profile) (b : Buffers) := (b.stage p).toNat - 5*p.stack

def Work (p : Profile) (b : Buffers) (m q : Bytes) :=
  ChangedWithin (workStart p b) ((b.stage p).toNat + 40) m q

def LocalChange (p : Profile) (b : Buffers) (m q : Bytes) :=
  ChangedWithin (workStart p b) ((b.stage p).toNat + 1264) m q

theorem Work.localChange (h : Work p b m q) : LocalChange p b m q := by
  intro j diff
  have := h j diff
  omega

theorem LocalChange.view (h : LocalChange p b m q) (g : Geometry p b) (a : View b m orig) :
    View b q orig := by
  intro j hj
  rw [← a j hj]
  apply Classical.byContradiction
  intro wrong
  have range := h _ wrong
  have mem : (b.stack p).Contains j := by
    obtain ⟨_,_,u,w,l,r,_⟩ := g.facts
    change (b.stackBase p).toNat ≤ j.toNat ∧
      j.toNat < (b.stackBase p).toNat + (writable p+p.stack)
    have low : (b.stackBase p).toNat ≤ workStart p b := by
      have below := g.below
      unfold workStart
      cases p <;> simp [Buffers.stage,Buffers.fp,Buffers.stackBase,writable,frame,Profile.stack,
        BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at below ⊢ <;> omega
    omega
  rcases hj with header|content
  · exact g.separate _ (by simp [Buffers.writes]) _ (by simp [Buffers.inputs]) _ mem header
  · exact g.separate _ (by simp [Buffers.writes]) _ (by simp [Buffers.inputs]) _ mem content

def Protects (p : Profile) (b : Buffers) (base : Address) (saved : List Address) :=
  ∀ j < saved.length, (base + BitVec.ofNat 64 (8*j)).toNat + 8 ≤ workStart p b ∨
    (b.stage p).toNat + 1264 ≤ (base + BitVec.ofNat 64 (8*j)).toNat

structure Retained (p : Profile) (b : Buffers) (base : Address) (saved : List Address)
    (orig m : Bytes) : Prop where
  view : View b m orig
  spill : Spill base saved m

theorem Retained.update (h : Retained p b base saved orig m)
    (g : Geometry p b) (safe : Protects p b base saved) (diff : LocalChange p b m q) :
    Retained p b base saved orig q := by
  refine ⟨diff.view g h.view,fun j hj => (ChangedWithin.word diff (safe j hj)).trans (h.spill j hj)⟩

end Quic.CertExts.Registered
