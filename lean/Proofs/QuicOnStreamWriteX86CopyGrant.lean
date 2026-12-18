import Proofs.QuicOnStreamWriteX86EnterCopy

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.Copy.Registered (EntryGeometry)
open Quic.StreamFree.Registered (subinside)

def payload (a : Invocation os) := a.b.copyBuffers os.profile a.x

theorem copy_geometry (e : Loaded load a) (room : Space a.x) (more : 0 < a.x.count) :
    EntryGeometry os.profile (payload a) :=
  (e.geometry.copyGrant e.input room more).geometry

theorem copy_ret (e : Loaded load a) : (payload a).returnPC = continuation a.calls.copy :=
  (return_sites e.link e.located e.incoming.1).2.2.2 a.x

theorem copy_sp (a : Invocation os) :
    (payload a).stack = frameBase a.b - 8 := by
  change a.b.childSP os.profile = _
  rw [Buffers.childSP,frame_eq a.b os]
  cases os <;> change a.b.fp _ - 8 = _ <;> bv_omega


theorem x86_regions (p : Copy.Registered.Public) (g : EntryGeometry os.profile p)
    (len : Quic.Copy.X86_64.image.length = Copy.Registered.imageSize os.profile)
    (stack : Quic.Put24.Contract.Profile.stack os.profile = 8) :
    p.src.toNat + p.count ≤ 2^64 ∧ p.dst.toNat + p.count ≤ 2^64 ∧
    Copy.Separated p.dst p.src p.count ∧
    (∀ v, Copy.Inside p.dst p.count v → ∀ i, i < Quic.Copy.X86_64.image.length → v ≠ Copy.address p.entry i) ∧
    (∀ v, Copy.Inside p.dst p.count v → ∀ i, i < 8 → v ≠ Copy.address p.stack i) ∧
    (∀ v, Copy.Inside p.dst p.count v → ∀ i, i < 8 → v ≠ Copy.address p.countPointer i) := by
  refine ⟨g.srcValid,g.dstValid,g.separatedSource,?_,?_,?_⟩
  · intro v hit i hi eq
    apply g.separatedImage v hit
    rw [eq]
    rw [len] at hi
    exact offset_in g.codeValid (a := p.entry) ⟨Nat.le_refl _,Nat.le_refl _⟩
      (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  · intro v hit i hi eq
    apply g.separatedStack v hit
    rw [eq]
    rw [← stack] at hi
    exact offset_in g.stackValid (a := p.stack) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  · intro v hit i hi eq
    apply g.separatedCount v hit
    rw [eq]
    exact offset_in g.countValid (a := p.countPointer) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi

theorem copy_entry (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) :
    ∃ d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os a.calls.copy),
      d.cpu = s ∧ Quic.Copy.X86_64.key d = payload a ∧
      Quic.Copy.X86_64.permittedEntry (copyOS os) (copyLoad os a.calls.copy) ⟨_,d⟩ := by
  have g := copy_geometry e room more
  have src : s.regs.rsi = (payload a).src := k.source
  have dst : s.regs.rdi = (payload a).dst := k.destination
  have arg : s.regs.rdx = (payload a).countPointer := k.size
  have sp := k.sp.trans (copy_sp a).symm
  have entry : (copyLoad os a.calls.copy).actualEntry = (payload a).entry := by
    cases os <;> exact e.located.copy.symm
  have ret : continuation (copyLoad os a.calls.copy) = (payload a).returnPC := by
    cases os <;> exact (copy_ret e).symm
  have link : s.mem.readSize .q s.regs.rsp = continuation (copyLoad os a.calls.copy) := by
    rw [ret,k.sp,k.link];cases os <;> rfl
  have len : Quic.Copy.X86_64.image.length = Copy.Registered.imageSize os.profile := by
    cases os <;> rfl
  have stack : Quic.Put24.Contract.Profile.stack os.profile = 8 := by cases os <;> rfl
  have df : s.flags.df = false := (congrArg Prod.fst k.held.ambient).trans e.direction
  have count : s.mem.readSize .q s.regs.rdx = BitVec.ofNat 64 a.x.count := by
    rw [k.size,read_word _ _ (request_cell e).fit,k.amount]
  have cont : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [k.sp,k.link]
    exact (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
      e.geometry.site (d := 215) (by rw [size];decide)⟩).2
  have length : (payload a).count = a.x.count := by simp only [payload,Buffers.copyBuffers]
  rw [← length] at count
  obtain ⟨sf,dfit,sep,code,stk,ct⟩ := x86_regions (os := os) _ g len stack
  let h : Quic.Copy.X86_64.Entry (copyLoad os a.calls.copy).actualEntry s :=
    ⟨k.pc.trans entry.symm,k.held.live,df,by rw [entry]; exact (k.held.frame.text e).copy,
      (payload a).count,count,by rw [length];exact e.input.smallCount,by rw [src];exact sf,
      by rw [dst];exact dfit,by rw [dst,src];exact sep,
      by rw [dst,entry];exact code,by rw [dst,sp];exact stk,by rw [dst,arg];exact ct,
      by rw [sp];exact e.geometry.child_aligned.trans stack,
      by rw [dst,src,arg];exact ⟨g.dstAligned,g.srcAligned,g.countAligned⟩,cont⟩
  let d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os a.calls.copy) := ⟨s,h⟩
  have key : Quic.Copy.X86_64.key d = payload a := by
    have resume : Copy.Registered.continuation (copyLoad os a.calls.copy) = (payload a).returnPC := ret
    simp only [Quic.Copy.X86_64.key,d,h,dst,src,arg,sp,entry,resume]
  refine ⟨d,rfl,key,rfl,?_,link⟩
  change EntryGeometry (copyOS os).profile (Quic.Copy.X86_64.key d)
  rw [key]; cases os <;> exact g

end Quic.OnStreamWrite.X86_64
