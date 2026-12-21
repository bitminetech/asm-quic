import Proofs.QuicFramesOutCopyFacts
import Proofs.QuicFramesOutX86CopyUnique
import Proofs.QuicCopyX86Baseline
import Proofs.QuicFramesOutX86ThroughHeader
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


def payload {os : OS} (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) :=
  copyKey os.profile a.b a.calls (a.b.atByte n) (sourceAt a.b q) (sendCount a.b q)

def copyEvents {os : OS} (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) :=
  Quic.Copy.X86_64.traceAt (payload a q n)

structure AtCopy {os : OS} (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) (s : Cpu) : Prop where
  frame : Framed a s
  room : PayloadRoom a.b q n
  aligned : copyAligned a.b q n
  amount : wordAt (bytes s.mem) (cell os.profile a.b (countSlot os.profile)) = sendWord a.b q
  pc : s.rip = a.b.child .copy
  live : s.ms = none
  direction : s.flags.df = false
  sp : s.regs.rsp = childSP os.profile a.b
  destination : s.regs.rdi = a.b.atByte n
  source : s.regs.rsi = sourceAt a.b q
  size : s.regs.rdx = cell os.profile a.b (countSlot os.profile)
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (copySite os.profile))

theorem AtCopy.small (k : AtCopy a q n s) : sendCount a.b q < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) k.room.range) (cryptoSmall a.b)

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)
open Quic.Copy.Registered (EntryGeometry)

theorem AtCopy.image (k : AtCopy a q n s) (z : CopyImage a) :
    Quic.Copy.X86_64.HasImage (a.b.child .copy) s.mem := by
  apply z.image _
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtCopy.geometry (k : AtCopy a q n s) (e : Loaded l a) (z : CopyImage a) :
    EntryGeometry os.profile (payload a q n) :=
  k.room.grant e.geometry a.calls k.aligned z.valid (fun v hv hit => (z.protectedData v hit).2.2.1 hv)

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

theorem AtCopy.granted (k : AtCopy a q n s) (e : Loaded l a) (z : CopyImage a) :
    ∃ d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os (a.calls (copySite os.profile))),
      d.cpu = s ∧ Quic.Copy.X86_64.key d = payload a q n ∧
      Quic.Copy.X86_64.permittedEntry (copyOS os) (copyLoad os (a.calls (copySite os.profile))) ⟨_,d⟩ := by
  have g := k.geometry e z
  have src : s.regs.rsi = (payload a q n).src := k.source
  have dst : s.regs.rdi = (payload a q n).dst := k.destination
  have arg : s.regs.rdx = (payload a q n).countPointer := k.size
  have sp := k.sp
  have entry : (copyLoad os (a.calls (copySite os.profile))).actualEntry = (payload a q n).entry := by
    cases os <;> exact copyTarget e.located
  have ret : continuation (copyLoad os (a.calls (copySite os.profile))) = (payload a q n).returnPC := by
    cases os <;> exact rfl
  have link : s.mem.readSize .q s.regs.rsp = continuation (copyLoad os (a.calls (copySite os.profile))) := by
    rw [k.link,ret];rfl
  have len : Quic.Copy.X86_64.image.length = Copy.Registered.imageSize os.profile := by
    cases os <;> rfl
  have stack : Quic.Put24.Contract.Profile.stack os.profile = 8 := by cases os <;> rfl
  have df : s.flags.df = false := k.direction
  have count : s.mem.readSize .q s.regs.rdx = BitVec.ofNat 64 (sendCount a.b q) := by
    rw [k.size,read_word _ _ (subvalid e.geometry.stack (countArea e.geometry)),k.amount,sendWord]
  have cont : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [k.link]
    exact (e.executable _ (copyResume e.geometry e.bound)).2
  have length : (payload a q n).count = sendCount a.b q := rfl
  rw [← length] at count
  obtain ⟨sf,dfit,sep,code,stk,ct⟩ := x86_regions (os := os) _ g len stack
  let h : Quic.Copy.X86_64.Entry (copyLoad os (a.calls (copySite os.profile))).actualEntry s :=
    ⟨k.pc.trans entry.symm,k.live,df,by rw [entry]; exact k.image z,
      (payload a q n).count,count,by rw [length];exact k.small,by rw [src];exact sf,
      by rw [dst];exact dfit,by rw [dst,src];exact sep,
      by rw [dst,entry];exact code,by rw [dst,sp];exact stk,by rw [dst,arg];exact ct,
      by rw [sp];exact e.geometry.nested_aligned.trans stack,
      by rw [dst,src,arg];exact ⟨g.dstAligned,g.srcAligned,g.countAligned⟩,cont⟩
  let d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os (a.calls (copySite os.profile))) := ⟨s,h⟩
  have key : Quic.Copy.X86_64.key d = payload a q n := by
    have resume : Copy.Registered.continuation (copyLoad os (a.calls (copySite os.profile))) = (payload a q n).returnPC := ret
    simp only [Quic.Copy.X86_64.key,d,h,dst,src,arg,sp,entry,resume]
    rfl
  refine ⟨d,rfl,key,rfl,?_,link⟩
  change EntryGeometry (copyOS os).profile (Quic.Copy.X86_64.key d)
  rw [key]; cases os <;> exact g

end Quic.FramesOut.X86_64
