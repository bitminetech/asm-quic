import Proofs.QuicTPIntX86_64WriterTrace
import Expected.QuicTPIntX86_64Call
import Proofs.QuicTPIntX86_64Saved
import Proofs.QuicTPIntX86_64Finish
import Proofs.QuicTPIntX86_64Restore

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem stagedReference (s : Cpu) (idValid : s.regs.r13.toNat < 2^62)
    (valValid : s.regs.r12.toNat < 2^62) :
    let combined := (stagedID s idValid ++ stagedValueLength s valValid) ++ stagedValue s valValid
    combined.length ≤ 17 ∧
      combined = Quic.TPInt.encode ⟨s.regs.r13.toNat,idValid⟩ ⟨s.regs.r12.toNat,valValid⟩ := by
  let i := UInt64.ofBitVec s.regs.r13
  let v := UInt64.ofBitVec s.regs.r12
  let w := (stagedID s idValid ++ stagedValueLength s valValid) ++ stagedValue s valValid
  let r := Quic.TPInt.encode ⟨i.toNat,idValid⟩ ⟨v.toNat,valValid⟩
  have ref := Quic.TPInt.reference_equal i v 24 idValid valValid
  have small : w.length ≤ 17 := by
    simpa only [w,stagedID,stagedValueLength,stagedValue,List.append_assoc,i,v] using ref.2.2.2.1
  refine ⟨small,?_⟩
  have res : Quic.TPInt.result ⟨i.toNat,idValid⟩ ⟨v.toNat,valValid⟩ 24 =
      (if (24 : Nat) < w.length then .error 1 else .ok w) := by
    simpa only [w,stagedID,stagedValueLength,stagedValue,List.append_assoc,i,v] using ref.2.2.2.2
  rw [if_neg (show ¬ (24 : Nat) < w.length by omega)] at res
  unfold Quic.TPInt.result at res
  change (if (24 : Nat) < r.length then Except.error (1 : UInt64) else Except.ok r) = Except.ok w at res
  split at res
  · contradiction
  · exact (Except.ok.inj res).symm

private theorem stagedReferenceAt (s a : Cpu) (e : CallEntry base s)
    (i : a.regs.r13 = s.mem.readSize .q s.regs.rdi) (v : a.regs.r12 = s.mem.readSize .q s.regs.rsi)
    (idValid : a.regs.r13.toNat < 2^62) (valValid : a.regs.r12.toNat < 2^62) :
    (stagedID a idValid ++ stagedValueLength a valValid) ++ stagedValue a valValid = expectedWire s e := by
  have h := (stagedReference a idValid valValid).2
  have same (x y x' y' : Val) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62)
      (hx' : x'.toNat < 2^62) (hy' : y'.toNat < 2^62) (ix : x = x') (vy : y = y') :
      Quic.TPInt.encode ⟨x.toNat,hx⟩ ⟨y.toNat,hy⟩ = Quic.TPInt.encode ⟨x'.toNat,hx'⟩ ⟨y'.toNat,hy'⟩ := by
    subst x' y'
    rfl
  exact h.trans (same _ _ _ _ idValid valValid e.idBound e.width.valueBound i v)

theorem call_equal : CallExpected := by
  intro base s e
  dsimp only
  let sp := stackBase s
  let wire := expectedWire s e
  let cap := s.mem.readSize .q s.regs.rdx
  let ret := s.mem.readSize .q s.regs.rsp
  obtain ⟨p,pr,pPC,pLive,pDF,pSP,pMem,pID,pVal,pCap,pOut,pCode,pWriter,pWidth,pFrame⟩ :=
    call_prefix_equal base s e
  have idValid : p.regs.r13.toNat < 2^62 := by rw [pID]; exact e.idBound
  have valValid : p.regs.r12.toNat < 2^62 := by rw [pVal]; exact e.width.valueBound
  have map : StageMap base p.regs.rsp := pSP.symm ▸ e.staging
  have width : p.mem.readSize .q (p.regs.rsp+56) =
      (Quic.TPInt.widthWord (UInt64.ofBitVec p.regs.r12) valValid).toBitVec := by
    refine pWidth.trans ?_
    have same (x y : Val) (eq : x = y) (h : x.toNat < 2^62) (k : y.toNat < 2^62) :
        (Quic.TPInt.widthWord (UInt64.ofBitVec x) h).toBitVec = (Quic.TPInt.widthWord (UInt64.ofBitVec y) k).toBitVec := by
      subst y
      rfl
    exact same _ _ pVal.symm e.width.valueBound valValid
  have reference := stagedReferenceAt s p e pID pVal idValid valValid
  change _ = wire at reference
  obtain ⟨a,b,z,r0,r1,r2,zPC,zLive,zDF,zCode,zSP,zCap,zOut,zCursor,zBytes,zFrame⟩ :=
    staging_equal base p idValid valValid map pPC pLive pDF pCode pWriter width
  rw [reference] at zCursor zBytes
  have small : wire.length ≤ 17 := by
    rw [← reference]
    exact (stagedReference p idValid valValid).1
  have zFrameBase : p.regs.rsp - 8 = sp := by rw [pSP]; unfold sp; bv_omega
  rw [zFrameBase] at zFrame
  have zsp : z.regs.rsp = sp+8 := zSP.trans pSP
  have zout : z.regs.r15 = s.regs.rcx := zOut.trans pOut
  have zcap : z.regs.r14 = cap := zCap.trans pCap
  have code : apart base 318 z.regs.r15 32 := by rw [zout]; exact e.codeOutput
  have stagedApart : apart (z.regs.rsp+32) wire.length z.regs.r15 32 := by
    intro i hi j hj
    rw [zsp,zout]
    have addr : address (sp+8+32) i = address sp (40+i) := by
      rw [← combineAddress]
      congr 1
      unfold address
      bv_omega
    rw [addr]
    exact e.stackOutput _ (by omega) _ hj
  obtain ⟨f,run,fPC,fLive,fDF,fCode,fSP,outcome⟩ :=
    finish_equal base z wire zPC zLive zDF zCode e.restoreCanonical (by omega)
      (by rw [zSP]; exact zCursor) code stagedApart (by rw [zSP]; exact zBytes)
  rw [zcap,zout] at outcome
  have fsp : f.regs.rsp = sp+8 := fSP.trans zsp
  have unchanged (q : Val) (outside : ∀ j < 8+wire.length, q ≠ address s.regs.rcx j) :
      f.mem.read q = z.mem.read q := by
    by_cases short : cap.toNat < wire.length
    · rw [if_pos short] at outcome
      rw [outcome.2]
    · rw [if_neg short] at outcome
      exact outcome.2.2.2 q outside
  have sameSlots (i : Nat) (lo : 112 ≤ i) (hi : i+8 ≤ 168) :
      f.mem.readSize .q (address sp i) = p.mem.readSize .q (address sp i) := by
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    change f.mem.read (address (address sp i) j) = p.mem.read (address (address sp i) j)
    rw [combineAddress]
    exact (unchanged _ (fun k hk => e.stackOutput _ (by omega) _ (by omega))).trans
      (zFrame _ (fun k hk => address_distinct_offsets sp _ _ (by omega) (by omega) (by omega)))
  have retAddr : f.regs.rsp+152 = address sp 160 := by rw [fsp]; unfold address; bv_omega
  have actualRetAddr : address sp 160 = s.regs.rsp := by unfold sp stackBase address; bv_omega
  have originalSlot : p.mem.readSize .q (address sp 160) =
      s.mem.readSize .q (address sp 160) := by
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    change p.mem.read (address (address sp 160) j) = s.mem.read (address (address sp 160) j)
    rw [combineAddress]
    exact pFrame _ (fun i hi => address_distinct_offsets sp _ _ (by omega) (by omega) (by omega))
  have backedUp : p.mem.readSize .q (address sp 160) = ret :=
    originalSlot.trans (congrArg (fun a => s.mem.readSize .q a) actualRetAddr)
  have returnAt : f.mem.readSize .q (f.regs.rsp+152) = ret :=
    (congrArg (fun a => f.mem.readSize .q a) retAddr).trans
      ((sameSlots 160 (by decide) (by decide)).trans backedUp)
  obtain ⟨t,exit,tPC,tLive,tMem,tRegs,tDF⟩ :=
    restore_equal base f ret fPC fLive fCode returnAt e.continuation
  obtain ⟨endState,last,events⟩ := restore_trace_equal base f ret fPC fLive fCode returnAt e.continuation
  cases exit.unique last
  rw [fsp] at events
  have status := congrArg Regs.rax tRegs
  change t.regs.rax = f.regs.rax at status
  have spFinal : t.regs.rsp = s.regs.rsp+8 := by
    have h := congrArg Regs.rsp tRegs
    change t.regs.rsp = f.regs.rsp+160 at h
    rw [h,fsp]
    unfold sp stackBase
    bv_omega
  have hold (i : Nat) (h : 112 ≤ i) (k : i+8 ≤ 168) :
      f.mem.readSize .q (address sp i) = (widthReturnMem base s e.width.valueBound).readSize .q (address sp i) :=
    (sameSlots i h k).trans (congrArg (fun m : Mem => m.readSize .q (address sp i)) pMem)
  obtain ⟨sx,sy,s12,s13,s14,s15⟩ := width_saved_registers base s e.width.valueBound
  have offset (i : Nat) : f.regs.rsp + BitVec.ofNat 64 i = address sp (8+i) := by
    rw [fsp]; unfold address
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have bx := congrArg Regs.rbx tRegs
  have bp := congrArg Regs.rbp tRegs
  have r12 := congrArg Regs.r12 tRegs
  have r13 := congrArg Regs.r13 tRegs
  have r14 := congrArg Regs.r14 tRegs
  have r15 := congrArg Regs.r15 tRegs
  change t.regs.rbx = f.mem.readSize .q (f.regs.rsp+144) at bx
  change t.regs.rbp = f.mem.readSize .q (f.regs.rsp+136) at bp
  change t.regs.r12 = f.mem.readSize .q (f.regs.rsp+128) at r12
  change t.regs.r13 = f.mem.readSize .q (f.regs.rsp+120) at r13
  change t.regs.r14 = f.mem.readSize .q (f.regs.rsp+112) at r14
  change t.regs.r15 = f.mem.readSize .q (f.regs.rsp+104) at r15
  rw [show f.regs.rsp+(144 : Val) = address sp 152 from offset 144,hold 152 (by decide) (by decide)] at bx
  rw [show f.regs.rsp+(136 : Val) = address sp 144 from offset 136,hold 144 (by decide) (by decide)] at bp
  rw [show f.regs.rsp+(128 : Val) = address sp 136 from offset 128,hold 136 (by decide) (by decide)] at r12
  rw [show f.regs.rsp+(120 : Val) = address sp 128 from offset 120,hold 128 (by decide) (by decide)] at r13
  rw [show f.regs.rsp+(112 : Val) = address sp 120 from offset 112,hold 120 (by decide) (by decide)] at r14
  rw [show f.regs.rsp+(104 : Val) = address sp 112 from offset 104,hold 112 (by decide) (by decide)] at r15
  refine ⟨t,⟨p,a,b,z,f,idValid,valValid,pSP,pID,pVal,zsp,zcap,zout,events,pr,r0,r1,r2,reference.symm,run,exit⟩,
    tPC,spFinal,tLive,tDF.trans fDF,bx.trans sx,bp.trans sy,r12.trans s12,r13.trans s13,
    r14.trans s14,r15.trans s15,?_,?_⟩
  · by_cases short : cap.toNat < wire.length
    · rw [if_pos short] at outcome ⊢
      refine ⟨status.trans outcome.1,?_⟩
      intro i hi
      rw [tMem,outcome.2]
      exact (zFrame _ (fun j hj h => e.stackOutput j (by omega) i hi h.symm)).trans
        (pFrame _ (fun j hj h => e.stackOutput j (by omega) i hi h.symm))
    · rw [if_neg short] at outcome ⊢
      rw [tMem]
      exact ⟨status.trans outcome.1,outcome.2.1,outcome.2.2.1⟩
  · intro q stack output
    rw [tMem]
    have tail := (zFrame q (fun j hj => stack j (by omega))).trans (pFrame q stack)
    by_cases short : cap.toNat < wire.length
    · rw [if_pos short] at outcome
      rw [outcome.2]
      exact tail
    · rw [if_neg short] at output
      exact (unchanged q output).trans tail

end Quic.TPInt.X86_64
