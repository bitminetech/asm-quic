import Proofs.QuicTPWriteX86Admit

namespace Quic.TPWrite.X86_64


open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : Varint}

open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

theorem Prepared.entry (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    TPInt.X86_64.CallEntry (a.b.child .integer) s := by
  have g := e.geometry
  have stack := g.shortStack (n := 168) (by cases os <;> decide)
  have valid := subvalid g.scratch stack
  have sep : ∀ d, d+8 ≤ 32 → d%8 = 0 →
      (Region.mk (field os.profile a.b d) 8).Disjoint ⟨a.b.stackBase os.profile,168⟩ := by
    intro d fit al v hv hs
    have eq : (Region.mk (a.b.stackBase os.profile) 168) = childStack os.profile a.b := by
      rw [← g.stackLayout.1]
      cases os <;> rfl
    rw [eq] at hs
    exact g.loanAway (n := 8) (by omega) (by decide) al v hs hv
  have outSep : (Region.mk (a.b.stackBase os.profile) 168).Disjoint
      ⟨field os.profile a.b 32,32⟩ := by
    rw [← g.stackLayout.1]
    have eq : 168 = (childStack os.profile a.b).size := by cases os <;> rfl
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
  have align : (a.b.childSP os.profile).toNat % 16 = 8 := by
    rw [g.child_aligned]
    cases os <;> rfl
  have room : 160 ≤ (a.b.childSP os.profile).toNat := by
    have ok := g.stackBound
    cases os <;> exact ok
  obtain ⟨body,width,writer⟩ := z.text s.mem h.framed
  have stk := g.shortStack (n := 160) (by cases os <;> decide)
  have low := g.shortStack (n := 112) (by cases os <;> decide)
  have atWidth : inside (Region.mk (a.b.stackBase os.profile) 168) (TPInt.X86_64.widthPointer s) 8 := by
    rw [TPInt.X86_64.widthPointer,h.lower e]
    exact inside_offset valid (d := 64) (by dsimp; decide) (by decide)
  have mid := offset_nat valid (d := 8) (w := 1) (by dsimp; decide) (by decide)
  have midA : (a.b.stackBase os.profile).toNat % 16 = 8 := by
    have := g.stackAlign
    have := g.below
    rw [g.stack_nat]
    cases os <;> simp only [HeapAlloc.X86_64.OS.profile,writable,frame,nestedFrame,Profile.stack] at * <;> omega
  have inputAway (d : Nat) (fit : d+8 ≤ 32) (al : d%8 = 0) :
      TPInt.X86_64.apart (field os.profile a.b d) 8 (a.b.stackBase os.profile) 160 := by
    have full := apartBytes (g.workValid (i := d) (n := 8) (by omega) (by decide) al)
      valid (sep d fit al)
    exact fun i hi j hj => full i hi j (by change j < 168; omega)
  constructor
  · constructor
    · constructor
      · exact body
      · exact h.pc
      · exact h.live
      · exact z.widthCanonical
      · rw [h.lower e]; exact g.safeCode z.bodyValid z.bodyApart stk
      · rw [h.lower e,h.arg]; exact inputAway 0 (by decide) (by decide)
      · rw [h.lower e,h.value]; exact inputAway 8 (by decide) (by decide)
      · rw [h.lower e,h.cap]; exact inputAway 16 (by decide) (by decide)
    · rw [h.sp]; exact room
    · rw [h.sp]; exact align
    · rw [h.value]; exact valV
    · rw [h.value]; exact val.2.2
    · rw [h.value,h.valueWord]; exact valB
    · exact z.widthValid
    · rw [h.lower e]; exact g.safeCode z.widthValid z.widthApart stk
    · exact width
    · exact z.widthMov
    · exact z.widthReturn
    · rw [h.value]
      exact fun q hi ho => sep 8 (by decide) (by decide) q hi (submem atWidth ho)
    · exact fun q hi ho => z.widthApart q hi (submem stack (submem atWidth ho))
  · rw [h.lower e]
    have atOut : inside (Region.mk (a.b.stackBase os.profile) 168)
        (a.b.stackBase os.profile + 8 + 80) 16 := by
      rw [BitVec.add_assoc]
      exact inside_offset valid (d := 88) (by dsimp; decide) (by decide)
    constructor
    · rw [BitVec.add_sub_cancel]; exact g.safeCode z.bodyValid z.bodyApart low
    · rw [BitVec.add_sub_cancel]; exact g.safeCode z.writerValid z.writerApart low
    · exact z.writerValid
    · exact z.writerCanonical
    · exact z.writerStart
    · exact z.resume
    · exact z.guard
    · change (a.b.stackBase os.profile + 8).toNat = (a.b.stackBase os.profile).toNat + 8 at mid
      omega
    · change (a.b.stackBase os.profile + 8).toNat = (a.b.stackBase os.profile).toNat + 8 at mid
      simp only [Region.Valid] at valid
      omega
    · change (a.b.stackBase os.profile + 8).toNat = (a.b.stackBase os.profile).toNat + 8 at mid
      omega
    · exact fun q hi ho => z.writerApart q hi (submem stack (submem atOut ho))
  · rw [h.arg,h.idWord]; exact keyB
  · rw [h.arg]; exact id.2.2
  · rw [h.cap]; exact cap.2.2
  · rw [h.out]; exact out.2.2
  · rw [h.arg]; exact idV
  · rw [h.cap]; exact capV
  · rw [h.out]; exact outV
  · rw [h.sp]
    have x := g.child_nat
    have y := g.fp_nat
    have := g.below
    simp only [Region.Valid]
    have := a.b.sp.isLt
    cases os <;> simp only [HeapAlloc.X86_64.OS.profile,writable,frame,nestedFrame,Profile.stack] at * <;> omega
  · rw [h.link]; exact e.resume k
  · exact z.restore
  · exact h.df
  · exact writer
  · rw [h.lower e]; exact g.safeCode z.writerValid z.writerApart stk
  · rw [h.out]; exact g.safeCode z.bodyValid z.bodyApart out.1
  · rw [h.lower e,h.out]; exact apartBytes valid outV outSep
  · rw [h.arg,h.out]; exact apartBytes idV outV (g.workApart (by decide) (by decide))
  · rw [h.value,h.out]; exact apartBytes valV outV (g.workApart (by decide) (by decide))
  · rw [h.cap,h.out]; exact apartBytes capV outV (g.workApart (by decide) (by decide))

end Quic.TPWrite.X86_64
