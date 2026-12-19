import Proofs.QuicTPWriteARM64Admit

namespace Quic.TPWrite.ARM64


open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : Varint}

open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

theorem Prepared.input (h : Prepared a k key v s) (i : Fin 3) :
    TPInt.ARM64.ptr s (BitVec.ofNat 5 i.val) = field os.profile a.b (8*i.val) := by
  match i with
  | ⟨0,_⟩ => exact h.arg
  | ⟨1,_⟩ => exact h.value
  | ⟨2,_⟩ => exact h.cap

theorem Prepared.entry (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    TPInt.ARM64.CallEntry (a.b.child .integer) s := by
  have g := e.geometry
  have stack := g.shortStack (n := 176) (by cases os <;> decide)
  have valid := subvalid g.scratch stack
  have sep : ∀ d, d+8 ≤ 32 → d%8 = 0 →
      (Region.mk (field os.profile a.b d) 8).Disjoint ⟨a.b.stackBase os.profile,176⟩ := by
    intro d fit al v hv hs
    have eq : (Region.mk (a.b.stackBase os.profile) 176) = childStack os.profile a.b := by
      rw [← g.stackLayout.1]
      cases os <;> rfl
    rw [eq] at hs
    exact g.loanAway (n := 8) (by omega) (by decide) al v hs hv
  have outSep : (Region.mk (a.b.stackBase os.profile) 176).Disjoint
      ⟨field os.profile a.b 32,32⟩ := by
    rw [← g.stackLayout.1]
    have eq : 176 = (childStack os.profile a.b).size := by cases os <;> rfl
    rw [eq]
    exact g.loanAway (by decide) (by decide) (by decide)
  have id := g.workFit (i := 0) (n := 8) (by decide) (by decide) (by decide)
  have idV := subvalid g.scratch id.1
  have val := g.workFit (i := 8) (n := 8) (by decide) (by decide) (by decide)
  have valV := subvalid g.scratch val.1
  have cap := g.workFit (i := 16) (n := 8) (by decide) (by decide) (by decide)
  have capV := subvalid g.scratch cap.1
  have out := g.workFit (i := 32) (n := 32) (by decide) (by decide) (by decide)
  have outV := subvalid g.scratch out.1
  have keyB : (BitVec.ofNat 64 key.val).toNat < 2^62 := by
    have := key.isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact this
  have valB : (BitVec.ofNat 64 v.val).toNat < 2^62 := by
    have := v.isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact this
  have align : (a.b.childSP os.profile).toNat % 16 = 0 := by
    rw [g.child_aligned]
    cases os <;> rfl
  have room : 176 ≤ (a.b.childSP os.profile).toNat := by
    have ok := g.stackBound
    cases os <;> exact ok
  obtain ⟨body,width,writer⟩ := z.text s.mem (MemoryFrame.outside h.framed) (MemoryFrame.perm h.framed)
  have read (i n : Nat) (ok : i+n ≤ 176) :
      s.mem.canRead (TPInt.ARM64.copyAt (a.b.stackBase os.profile) i) n = true := by
    by_cases zero : n = 0
    · subst n; rfl
    exact Framed.read e h.framed _ _ (.inr (.inr (.inr (Geometry.inStack
      (subinside stack (inside_offset valid ok (by omega)))))))
  have write (i n : Nat) (ok : i+n ≤ 176) :
      s.mem.canWrite (TPInt.ARM64.copyAt (a.b.stackBase os.profile) i) n = true := by
    by_cases zero : n = 0
    · subst n; rfl
    exact Framed.write e h.framed _ _ (.inr (.inr (subinside stack
      (inside_offset valid ok (by omega)))))
  constructor
  · constructor <;> try simp only [h.sp,h.lower e,h.arg,h.value,h.cap,h.valueWord]
    · exact body
    · exact width
    · exact h.pc
    · exact h.live
    · exact align
    · exact room
    · exact g.safeCode z.bodyValid z.bodyApart stack
    · exact g.safeCode z.widthValid z.widthApart stack
    · intro i
      rw [h.input i]
      exact apartBytes (g.workValid (by omega) (by decide) (by omega)) valid
        (sep (8*i.val) (by omega) (by omega))
    · exact Framed.read e h.framed _ _ (.inr (.inr (.inr (Geometry.inStack id.1))))
    · exact Framed.read e h.framed _ _ (.inr (.inr (.inr (Geometry.inStack val.1))))
    · exact Framed.read e h.framed _ _ (.inr (.inr (.inr (Geometry.inStack cap.1))))
    · exact val.2.2
    · exact valV
    · exact valB
    · exact z.widthValid
    · exact fun i => write (8*i.val) 8 (by omega)
  · exact writer
  · rw [h.lower e]
    exact g.safeCode z.writerValid z.writerApart stack
  · exact z.writerValid
  · rw [h.lower e]; exact read
  · rw [h.lower e]; exact write
  · rw [h.out]
    intro i n ok
    by_cases zero : n = 0
    · subst n; rfl
    exact Framed.write e h.framed _ _ (.inr (.inr (subinside out.1
      (inside_offset outV ok (by omega)))))
  · rw [h.lower e,h.out]
    exact apartBytes valid outV outSep
  · rw [h.out]
    exact g.safeCode z.bodyValid z.bodyApart out.1
  · intro i
    rw [h.input i]
    exact (g.workFit (i := 8*i.val) (n := 8) (by omega) (by decide) (by omega)).2.2
  · rw [h.out]; exact out.2.2
  · intro i
    rw [h.input i]
    exact g.workValid (i := 8*i.val) (n := 8) (by omega) (by decide) (by omega)
  · rw [h.out]; exact outV
  · intro i
    rw [h.out,h.input i]
    exact apartBytes outV (g.workValid (i := 8*i.val) (n := 8) (by omega) (by decide) (by omega))
      (fun q o r => g.workApart (i := 8*i.val) (by omega) (by omega) q r o)
  · rw [h.link]; exact e.resume z k
  · rw [h.arg,h.idWord]; exact keyB

end Quic.TPWrite.ARM64
