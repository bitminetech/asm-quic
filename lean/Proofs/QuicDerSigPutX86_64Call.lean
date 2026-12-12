import Proofs.QuicDerSigPutX86_64Memory
import Proofs.QuicDerSigPutGeometry
import Proofs.QuicDerSigPutReference

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (address address_add address_zero callReturn contains_address region slice slice_ext)
open Quic.Put24.Contract (Load)

theorem callOffset (os : OS) (second : Bool) :
    nestedSite os.profile second + os.profile.callLength = (if second then 65 else 32) := by
  cases os <;> cases second <;> decide

theorem nestedLoad {os : OS} {l a b : Load os.profile} {g : Guest} {t : Cpu}
    (e : Loaded os l g) (links : Linked l a b) (second : Bool)
    (pc : (if second then b else a).actualEntry = t.rip)
    (live : t.ms = none)
    (image : Quic.DerIntPut.X86_64.HasImage (nestedEntry l) t.mem)
    (sameSource : ∀ p, (key (os := os) l g).source.Contains p → t.mem.read p = g.cpu.mem.read p)
    (args : let q := integerKey os.profile (key (os := os) l g) second (if second then 65 else 32)
      t.regs.rdi = q.src ∧ t.regs.rsi = q.dst ∧ t.regs.rdx = q.written ∧ t.regs.rsp = q.stack ∧
      t.mem.readSize .q t.regs.rsp = q.returnPC) :
    Quic.DerIntPut.X86_64.Loaded os (if second then b else a) {g with cpu := t} ∧
      Quic.DerIntPut.X86_64.key (os := os) (if second then b else a) t =
        integerKey os.profile (key (os := os) l g) second (if second then 65 else 32) := by
  let p := key (os := os) l g
  let off := if second then 65 else 32
  let q := integerKey os.profile p second off
  let callee := if second then b else a
  have ce : callee.actualEntry = nestedEntry l := by
    cases second
    · exact links.firstEntry
    · exact links.secondEntry
  have cc : callee.actualCall = address l.actualEntry (nestedSite os.profile second) := by
    cases second
    · exact links.firstCall
    · exact links.secondCall
  have cr : callReturn callee = q.returnPC := by
    rw [callReturn, cc]
    change address (address l.actualEntry (nestedSite os.profile second)) os.profile.callLength = q.returnPC
    rw [address_add, callOffset]
    rfl
  have identity : callee.linkedEntry = Quic.DerIntPut.linkedEntry os.profile ∧
      callee.linkedCall ∈ Quic.DerIntPut.linkedCalls os.profile := by
    cases second
    · rw [show callee = a from rfl, links.firstIdentity.1, links.firstIdentity.2]
      cases os <;> decide
    · rw [show callee = b from rfl, links.secondIdentity.1, links.secondIdentity.2]
      cases os <;> decide
  have firstBound : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  have stackSize : stackBytes os.profile = 48 := by cases os <;> rfl
  have aligned : q.stack.toNat % 16 = 8 := by
    change (p.stackBase os.profile).toNat % 16 = 8
    rw [stackBaseNat e.geometry, stackSize]
    change (p.sp.toNat - 48) % 16 = 8
    have lo : 48 ≤ p.sp.toNat := by
      have h := e.geometry.stackNonWrapping
      rwa [stackSize] at h
    have initial : p.sp.toNat % 16 = 8 := e.stackAligned
    omega
  have alignedWord : (p.stackBase os.profile).toNat % 8 = 0 := by
    change q.stack.toNat % 8 = 0
    omega
  have returnWidth : Quic.DerIntPut.returnWidth os.profile = 1 := by cases os <;> rfl
  have fits : off + Quic.DerIntPut.returnWidth os.profile ≤ imageX86_64.length := by
    rw [returnWidth]
    cases second <;> decide
  have geometry := integerGeometry e.geometry firstBound second off fits alignedWord
  obtain ⟨srcValid, srcInside⟩ := integerSourceFits e.geometry second off
  obtain ⟨dstValid, dstInside⟩ := integerDestinationFits e.geometry firstBound second off
  obtain ⟨cntValid, cntInside⟩ := integerCountFits e.geometry second off
  have inputSame : slice t.mem.read q.src 32 = slice g.cpu.mem.read q.src 32 := by
    apply slice_ext
    intro i hi
    exact sameSource _ (srcInside _ (contains_address srcValid hi))
  have calleeKey : Quic.DerIntPut.X86_64.key (os := os) callee t = q := by
    unfold Quic.DerIntPut.X86_64.key
    dsimp only
    rw [args.1, args.2.1, args.2.2.1, args.2.2.2.1, ce, cr, inputSame]
    cases second <;> simp [q, integerKey, p, key, scalarControl, address_zero]
  have src (i : Nat) (hi : i < 32) :
      g.readable (address t.regs.rdi i) ∧ canonical (address t.regs.rdi i) = true := by
    rw [args.1]
    exact e.readable _ (.inl (srcInside _ (contains_address srcValid hi)))
  have dst (i : Nat) (hi : i < 35) :
      g.writable (address t.regs.rsi i) ∧ canonical (address t.regs.rsi i) = true := by
    rw [args.2.1]
    exact e.writable _ (.inl (dstInside _ (contains_address dstValid hi)))
  have cnt (i : Nat) (hi : i < 8) :
      g.writable (address t.regs.rdx i) ∧ canonical (address t.regs.rdx i) = true := by
    rw [args.2.2.1]
    exact e.writable _ (.inr (.inr (cntInside _ (contains_address cntValid hi))))
  have stack (i : Nat) (hi : i < 8) :
      g.readable (address t.regs.rsp i) ∧ canonical (address t.regs.rsp i) = true := by
    rw [args.2.2.2.1]
    have big : (region (p.stackBase os.profile) 56).Valid := by cases os <;> exact e.geometry.stackValid
    have inner : (p.stack os.profile).Contains (address q.stack i) := by
      cases os <;> exact contains_address big (show i < 56 by omega)
    exact e.readable _ (.inr inner)
  have codeLen : Quic.DerIntPut.imageExtent os.profile = Quic.DerIntPut.X86_64.image.length := by
    cases os <;> rfl
  have code (i : Nat) (hi : i < Quic.DerIntPut.X86_64.image.length) :
      g.executable (address callee.actualEntry i) ∧ canonical (address callee.actualEntry i) = true := by
    rw [ce]
    have valid := e.geometry.codeValid.2.1
    rw [codeLen] at valid
    exact e.executable _ (.inr (contains_address valid hi))
  have returnAt : (region l.actualEntry imageX86_64.length).Contains (callReturn callee) := by
    rw [cr]
    exact contains_address e.geometry.codeValid.1 (by rw [returnWidth] at fits; omega)
  have returned := e.executable _ (.inl returnAt)
  refine ⟨?_, calleeKey⟩
  refine {
    identity := identity
    geometry := ?_
    pc := pc.symm
    live := live
    image := ?_
    stackAligned := ?_
    returnWord := args.2.2.2.2.trans cr.symm
    canonical := returned.2
    sourceRAM := fun i hi => (src i hi).1
    destinationRAM := fun i hi => (dst i hi).1
    lengthRAM := fun i hi => (cnt i hi).1
    stackRAM := fun i hi => (stack i hi).1
    codeRAM := fun i hi => (code i hi).1
    returnRAM := returned.1
    canonicalAddresses := ⟨fun i hi => (src i hi).2, fun i hi => (dst i hi).2,
      fun i hi => (cnt i hi).2, fun i hi => (stack i hi).2, fun i hi => (code i hi).2⟩
    returnOutside := ?_ }
  · change Quic.DerIntPut.EntryGeometry os.profile (Quic.DerIntPut.X86_64.key (os := os) callee t)
    rw [calleeKey]
    exact geometry
  · change Quic.DerIntPut.X86_64.HasImage callee.actualEntry t.mem
    rw [ce]
    exact image
  · change t.regs.rsp.toNat % 16 = 8
    rwa [args.2.2.2.1]
  · change ¬ (region callee.actualEntry 95).Contains (callReturn callee)
    rw [ce]
    have size : Quic.DerIntPut.imageExtent os.profile = 95 := by cases os <;> rfl
    rw [← size]
    exact e.geometry.wrapperInteger _ returnAt

end Quic.DerSigPut.X86_64
