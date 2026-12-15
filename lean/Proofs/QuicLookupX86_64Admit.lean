import Proofs.QuicLookupX86_64Memory

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
variable {os : OS} {k : TableKind} {c : Call os k} {s : Cpu}

theorem stackSize (os : OS) : owned os.profile = 16 ∧ os.profile.stack = 8 := by
  cases os <;> decide

theorem outerLink (f : Kept c s) : s.mem.readSize .q (c.d.b.low+16) = c.d.b.ret := by
  rw [f.read64, c.link]
  have h := c.d.quietOuter
  rw [(stackSize os).2] at h
  simpa only [Buffers.sp,atByte,(stackSize os).1] using h

theorem imageAt (f : Kept c s) : Slot.X86_64.HasImage c.d.b.target s.mem := by
  have a := c.d.sameChild c.s.mem.read s.mem.read f c.loaded
  have same : Slot.Registered.image os.profile = Slot.Registered.image .linuxX86 := by
    cases os <;> rfl
  rw [same] at a
  unfold Slot.X86_64.HasImage Slot.X86_64.memoryImage
  apply List.ext_getElem
  · simp
  · intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    exact congrArg UInt8.ofBitVec (a i hi)

theorem canonicalAt (c : Call os k) {i : Nat} (hi : i < 45) :
    canonical (atByte c.d.b.target i) = true :=
  c.canon (c.d.b.callee os.profile) (by simp) _
    (member (c.d.valid.code _ (by simp)).1 (by rw [childWidth];exact hi))

theorem admit (f : Kept c s) (ptr : Slot.X86_64.ptrs s = c.d.b.ptrs os.profile k)
    (word : s.mem.readSize .q (c.d.b.low+8) = c.d.v.stride)
    (live : s.ms = none) (pc : s.rip = c.d.b.target)
    (ret : s.mem.readSize .q c.d.b.low = c.d.b.entry+43) : Admitted c s := by
  have fp : c.d.b.fp os.profile = c.d.b.low+8 := by cases os <;> rfl
  have str : c.d.b.stride os.profile = c.d.b.low+8 := by
    unfold Buffers.stride
    rw [fp,show (Slot.Registered.Frame.forProfile os.profile).stride = 0 by cases os <;> rfl]
    simp [atByte]
  have ready := f.agree ptr (by rw [str,word])
  refine ⟨?_,ptr,ready⟩
  simp only [Slot.X86_64.ptrs,Buffers.ptrs,Slot.Registered.Pointers.mk.injEq] at ptr
  obtain ⟨state,table,count,stride,handle,out,sp⟩ := ptr
  have code := c.d.valid.code (c.d.b.callee os.profile) (by simp)
  have retOK : canonical (c.d.b.entry+43) = true :=
    c.canon (c.d.b.code os.profile k) (by simp) _
      (member (i := 43) (c.d.valid.code _ (by simp)).1 (by rw [codeWidth];decide))
  refine ⟨?_,?_,?_⟩
  · rw [c.d.target]
    refine ⟨pc,live,imageAt f,canonicalAt c (i := 37) (by decide),canonicalAt c (i := 39) (by decide),
      by rw [sp,ret];exact retOK,?_,?_⟩
    · rw [out]
      intro i j hi hj eq
      change atByte c.d.b.target i = atByte c.d.b.output j at eq
      exact code.2.2.2.1 _ (c.d.outputByte hj)
        (eq ▸ (member (i := i) code.1 (by rw [childWidth];exact hi)))
    · rw [sp,out]
      intro i j hi hj eq
      change atByte c.d.b.low i = atByte c.d.b.output j at eq
      have fit : i < (c.d.b.stack os.profile).size := by
        rw [Buffers.stack];simp only [(stackSize os).1,(stackSize os).2];omega
      exact c.d.valid.writeSep.2.2 _ (c.d.outputByte hj) (eq ▸ member c.d.valid.stack fit)
  · rw [sp,ret,c.d.branchPC,Buffers.branch]
    have h : (Linked.branch os.profile k).off = 38 := by cases os <;> cases k <;> rfl
    rw [h,atByte,BitVec.add_assoc]
    rfl
  · rw [state,table,count,stride,handle,out,sp,← fp]
    exact c.d.linked _ _ (Kept.text f) c.d.imageIn.1

end Quic.Lookup.X86_64
