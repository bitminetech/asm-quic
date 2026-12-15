import Proofs.QuicLookupARM64Memory

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
variable {os : OS} {k : TableKind} {c : Call os k} {s : State}

theorem frameSize (os : OS) : owned os.profile = 32 ∧ os.profile.stack = 0 := by
  cases os <;> decide

theorem codeWidth (c : Call os k) : (c.d.b.code os.profile k).size = 52 := by
  cases os <;> cases k <;> rfl
theorem childWidth (c : Call os k) : (c.d.b.callee os.profile).size = 76 := by cases os <;> rfl

theorem stackFit (c : Call os k) {i n : Nat} (hi : i+n ≤ 32) (hn : 0 < n) :
    inside (c.d.b.frame os.profile) (atByte c.d.b.low i) n := by
  have h := c.d.valid.sp
  rw [(frameSize os).1] at h
  unfold inside
  rw [disp (by omega)]
  simp only [Buffers.frame,(frameSize os).1]
  omega

theorem imageAt (f : Kept c s) : Slot.ARM64.HasImage c.d.b.target s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.child i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply c.d.quietText (r := c.d.b.callee os.profile) (by simp)
  have bound : i.val < 19 := i.isLt
  rw [childWidth];omega

theorem callerImage (f : Kept c s) : HasImage k c.d.b.entry s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.code i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply c.d.quietText (r := c.d.b.code os.profile k) (by simp)
  have bound : i.val < 13 := Nat.lt_of_lt_of_eq i.isLt (by cases k <;> rfl)
  rw [codeWidth];omega

theorem admit (f : Kept c s) (ptr : Slot.ARM64.ptrs s = c.d.b.ptrs os.profile k)
    (word : s.mem.read64 (c.d.b.low+16) = c.d.v.stride)
    (live : s.status = .Running) (pc : s.pc = c.d.b.target)
    (ret : reg s 30 = c.d.b.entry+44) : Admitted c s := by
  have fp : c.d.b.fp os.profile = c.d.b.low := by
    simp [Buffers.fp,atByte,(frameSize os).2]
  have str : c.d.b.stride os.profile = c.d.b.low+16 := by
    unfold Buffers.stride
    rw [fp,show (Slot.Registered.Frame.forProfile os.profile).stride = 16 by cases os <;> rfl];rfl
  have ready := f.agree ptr (by rw [str,word])
  refine ⟨?_,ptr,ready⟩
  simp only [Slot.ARM64.ptrs,Buffers.ptrs,Slot.Registered.Pointers.mk.injEq] at ptr
  obtain ⟨state,table,count,stride,handle,out,sp⟩ := ptr
  have code := c.d.valid.code (c.d.b.callee os.profile) (by simp)
  have rd (a : Address) (fit : inside c.d.b.ram a 4) :=
    f.readable _ _ (c.read c.d.b.ram (by simp) a 4 fit)
  have addr : Slot.ARM64.candidateAddr s =
      c.d.b.state + (Slot.ARM64.values s).offset := by
    unfold Slot.ARM64.candidateAddr
    rw [state];rfl
  refine ⟨?_,?_,?_⟩
  · rw [c.d.target]
    refine ⟨pc,live,imageAt f,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [table]
      exact f.readable _ _ (c.read c.d.b.ram (by simp) _ _ c.d.tableWord.1.2)
    · rw [count]
      exact f.readable _ _ (c.read c.d.b.ram (by simp) _ _ c.d.countWord.1.2)
    · rw [stride,str]
      exact f.readable _ _ (c.read (c.d.b.frame os.profile) (by simp) _ _
        (stackFit c (i := 16) (n := 8) (by decide) (by decide)))
    · rw [handle]
      exact f.readable _ _ (c.read c.d.b.input (by simp) _ _ ⟨Nat.le_refl _,Nat.le_refl _⟩)
    · intro yes
      rw [addr]
      apply rd
      have fit := (innerBound c.d ready yes).1
      simp only [Within,inside] at fit ⊢
      omega
    · intro yes _
      rw [addr]
      apply rd
      have fit := (innerBound c.d ready yes).1
      simp only [Within,Region.Valid,inside] at fit ⊢
      have e := disp (base := c.d.b.state + (Slot.ARM64.values s).offset) (n := 4) (by omega)
      change (c.d.b.state + (Slot.ARM64.values s).offset + 4).toNat = _ at e
      rw [e]
      omega
    · rw [out,f.writeable]
      exact c.write c.d.b.result (by simp) _ _ ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [out]
      intro i j hi hj eq
      change atByte c.d.b.target i = atByte c.d.b.output j at eq
      exact code.2.2.2.1 _ (c.d.outputByte hj)
        (eq ▸ (member (i := i) code.1 (by rw [childWidth];exact hi)))
  · change reg s 30 = _
    rw [ret,c.d.branchPC,Buffers.branch]
    have h : (Linked.branch os.profile k).off = 40 := by cases os <;> cases k <;> rfl
    rw [h,atByte,BitVec.add_assoc]
    rfl
  · rw [state,table,count,stride,handle,out,sp,← fp]
    apply c.d.linked _ _ (Kept.text f)
    rw [show (Linked.image os.profile k).length = 52 by cases os <;> cases k <;> rfl]
    exact (f.executable _ _).trans c.exec

end Quic.Lookup.ARM64
