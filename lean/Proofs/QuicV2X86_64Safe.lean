import Proofs.QuicV2X86_64Walk
import Expected.QuicV2X86_64Baseline

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {k : Public}

theorem Call.leaf (a : Call os) : a.key.leaf = a.key.base - 57968 := by
  change (Linked.sites os.profile).leaf + a.l.slide = a.l.actualEntry - 57968
  rw [a.l.entryIdentity,a.linked.1.entry,BitVec.add_comm _ a.l.slide,BitVec.add_comm _ a.l.slide,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have point (o : OS) : (Linked.sites o.profile).leaf =
      (Linked.sites o.profile).entry + (-57968) := by cases o <;> decide +kernel
  exact congrArg (a.l.slide + ·) (point os)

theorem Call.code (a : Call os) : CanonicalCode a.key.base := by
  refine ⟨a.grants.body,?_⟩
  rw [← a.leaf]
  have h : canonical (relativeAddress a.key.leaf 0) = true := a.grants.decoder 0 (by decide)
  simpa [relativeAddress] using h

theorem shift (b : Val) (i j : Nat) :
    relativeAddress (relativeAddress b i) j = relativeAddress b (i+j) := by
  simp only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]

theorem subApart {x b : Val} {m n off len : Nat} (h : Apart x m b n) (small : off+len ≤ m) :
    Apart (relativeAddress x off) len b n := by
  intro i hi
  rw [shift]
  exact h _ (by omega)

theorem reverseApart {x b : Val} {m n : Nat} (h : Apart x m b n) : Apart b n x m :=
  fun i hi j hj => Ne.symm (h j hj i hi)

theorem beginSafe (g : Grants k) : Safe k.base (beginRows k) := by
  simp [Safe,beginRows,bare,write,read]
  exact ⟨subApart (off := 136) g.frameBody (by decide),
    subApart (off := 128) g.frameBody (by decide),
    subApart (off := 120) g.frameBody (by decide),
    subApart (off := 112) g.frameBody (by decide),
    subApart (off := 104) g.frameBody (by decide),
    subApart (off := 96) g.frameBody (by decide),
    fun i hi => g.frameBody i (by omega)⟩
theorem testSafe (g : Grants k) : Safe k.base (testRows k) := by
  simp [Safe,testRows,bare,write,read]

theorem dispatchSafe (g : Grants k) : Safe k.base (dispatchRows k) := by
  simp [Safe,dispatchRows,bare,write,read]

theorem setupSafe (g : Grants k) : Safe k.base (setupRows k) := by
  simp [Safe,setupRows,bare,write,read]
  exact ⟨subApart (off := 72) g.frameBody (by decide),
    subApart (off := 80) g.frameBody (by decide),
    subApart (off := 48) g.frameBody (by decide)⟩
theorem callSafe (g : Grants k) : Safe k.base (callRows k) := by
  simp [Safe,callRows,bare,write,read]
  exact fun i hi => g.frameBody i (by omega)
theorem checkSafe (g : Grants k) : Safe k.base (checkRows k) := by
  simp [Safe,checkRows,bare,write,read]

theorem goodSafe (g : Grants k) : Safe k.base (goodRows k) := by
  simp [Safe,goodRows,bare,write,read]
  exact ⟨fun i hi => g.outBody i (by omega),
    subApart (off := 8) g.outBody (by decide),
    subApart (off := 16) g.outBody (by decide)⟩
theorem badSafe (g : Grants k) : Safe k.base (badRows k) := by
  simp [Safe,badRows,bare,write,read]

theorem endSafe (g : Grants k) : Safe k.base (endRows k) := by
  simp [Safe,endRows,bare,write,read]

theorem copySafe (g : Grants k) (j : Nat) (hj : j < 8) : Safe k.base (copyRows k j) := by
  simp [Safe,copyRows,bare,write,read]
  have eq : relativeAddress (fp k+40#64) j = relativeAddress (fp k) (40+j) := shift _ 40 _
  rw [eq]
  exact subApart g.frameBody (by omega)

end Quic.V2.X86_64
