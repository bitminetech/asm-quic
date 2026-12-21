import Proofs.QuicPacketBuildZeroFacts
import Proofs.QuicPacketBuildX86ZeroUnique
import Proofs.QuicZeroX86Baseline
import Proofs.QuicPacketBuildX86ZeroSetup

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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



def clearKey {os : OS} (a : Invocation os) :=
  zeroKey os.profile a.b a.calls

def zeroEvents {os : OS} (a : Invocation os) :=
  Quic.Zero.X86_64.traceAt (clearKey a)

structure AtZero {os : OS} (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  amount : wordAt (bytes s.mem) (cell os.profile a.b (countSlot os.profile)) = 160
  pc : s.rip = a.b.child .clear
  live : s.ms = none
  direction : s.flags.df = false
  sp : s.regs.rsp = childSP os.profile a.b
  destination : s.regs.rdi = a.b.packet
  size : s.regs.rsi = cell os.profile a.b (countSlot os.profile)
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (zeroSite os.profile))

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)
open Quic.Zero.Registered (EntryGeometry)

theorem AtZero.image (k : AtZero a s) (z : ZeroImage a) :
    Quic.Zero.X86_64.HasImage (a.b.child .clear) s.mem := by
  apply z.image _
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtZero.geometry (k : AtZero a s) (e : Loaded l a) (z : ZeroImage a) :
    EntryGeometry os.profile (clearKey a) :=
  zeroGeometry e.geometry a.calls z.valid (fun v hv hit => (z.protectedData v hit).2.1 hv)

theorem x86_regions (p : Zero.Registered.Public) (g : EntryGeometry os.profile p)
    (len : Quic.Zero.X86_64.image.length = Zero.Registered.imageSize os.profile)
    (stack : Quic.Put24.Contract.Profile.stack os.profile = 8) :
    p.dst.toNat + p.count ≤ 2^64 ∧
    (∀ v, Zero.Inside p.dst p.count v → ∀ i, i < Quic.Zero.X86_64.image.length → v ≠ Zero.address p.entry i) ∧
    (∀ v, Zero.Inside p.dst p.count v → ∀ i, i < 8 → v ≠ Zero.address p.stack i) ∧
    (∀ v, Zero.Inside p.dst p.count v → ∀ i, i < 8 → v ≠ Zero.address p.countPointer i) := by
  refine ⟨g.dstValid,?_,?_,?_⟩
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

theorem AtZero.granted (k : AtZero a s) (e : Loaded l a) (z : ZeroImage a) :
    ∃ d : Quic.Zero.X86_64.Loaded (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))),
      d.cpu = s ∧ Quic.Zero.X86_64.key d = clearKey a ∧
      Quic.Zero.X86_64.permittedEntry (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) ⟨_,d⟩ := by
  have g := k.geometry e z
  have dst : s.regs.rdi = (clearKey a).dst := k.destination
  have arg : s.regs.rsi = (clearKey a).countPointer := k.size
  have sp := k.sp
  have entry : (zeroLoad os (a.calls (zeroSite os.profile))).actualEntry = (clearKey a).entry := by
    cases os <;> exact zeroTarget e.located
  have ret : continuation (zeroLoad os (a.calls (zeroSite os.profile))) = (clearKey a).returnPC := by
    cases os <;> exact rfl
  have link : s.mem.readSize .q s.regs.rsp = continuation (zeroLoad os (a.calls (zeroSite os.profile))) := by
    rw [k.link,ret];rfl
  have len : Quic.Zero.X86_64.image.length = Zero.Registered.imageSize os.profile := by
    cases os <;> rfl
  have stack : Quic.Put24.Contract.Profile.stack os.profile = 8 := by cases os <;> rfl
  have df : s.flags.df = false := k.direction
  have count : s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 (160) := by
    rw [k.size,read_word _ _ (subvalid e.geometry.stack (countArea e.geometry)),k.amount];rfl
  have cont : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [k.link]
    exact (e.executable _ (zeroResume e.geometry e.incoming.1 e.located e.link)).2
  have length : (clearKey a).count = 160 := rfl
  rw [← length] at count
  obtain ⟨dfit,code,stk,ct⟩ := x86_regions (os := os) _ g len stack
  let h : Quic.Zero.X86_64.Entry (zeroLoad os (a.calls (zeroSite os.profile))).actualEntry s :=
    ⟨k.pc.trans entry.symm,k.live,df,by rw [entry]; exact k.image z,
      (clearKey a).count,count,by rw [length];decide,
      by rw [dst];exact dfit,
      by rw [dst,entry];exact code,by rw [dst,sp];exact stk,by rw [dst,arg];exact ct,
      by rw [sp];exact e.geometry.nested_aligned.trans stack,
      by rw [dst,arg];exact ⟨g.dstAligned,g.countAligned⟩,cont⟩
  let d : Quic.Zero.X86_64.Loaded (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) := ⟨s,h⟩
  have key : Quic.Zero.X86_64.key d = clearKey a := by
    have resume : Zero.Registered.continuation (zeroLoad os (a.calls (zeroSite os.profile))) = (clearKey a).returnPC := ret
    simp only [Quic.Zero.X86_64.key,d,h,dst,arg,sp,entry,resume]
    rfl
  refine ⟨d,rfl,key,rfl,?_,link⟩
  change EntryGeometry (zeroOS os).profile (Quic.Zero.X86_64.key d)
  rw [key]; cases os <;> exact g

end Quic.PacketBuild.X86_64
