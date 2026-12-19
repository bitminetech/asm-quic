import Proofs.QuicCryptoOutX86Allocate
import Proofs.QuicCryptoOutX86Finish
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 99 + 5 + (-21432) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-21328) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

theorem append_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 174 + 5 + (-2067) = (buffers a).append := by
  have h := call_target e e.link.append (-1888) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.append.symm

theorem alloc_canonical (e : Loaded load a) : canonical a.b.alloc = true := by
  let image := a.b.allocCode os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.allocCode]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem append_canonical (e : Loaded load a) : canonical a.b.append = true := by
  let image := a.b.appendCode os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.appendCode]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem nested_cell (e : Loaded load a) :
    Cell os.profile (buffers a) (frameBase (buffers a)-8) ∧
    (frameBase (buffers a)-8).toNat+8 = (frameBase (buffers a)).toNat := by
  have ok : os.profile.stack = 8 := by cases os <;> rfl
  have addr : frameBase (buffers a) - 8 = a.b.childSP os.profile := by
    rw [frame_eq _ os,Buffers.childSP,ok]
    rfl
  have region := e.geometry.nested
  have align := e.geometry.child_aligned
  have nat := e.geometry.child_nat
  rw [ok] at region align nat
  rw [addr,frame_eq _ os]
  have := e.geometry.fp_nat
  have lo := e.geometry.below
  have sz : Registered.frame os.profile = 72 := by cases os <;> rfl
  unfold writable at lo
  exact ⟨⟨Geometry.inStack region,region,subvalid e.geometry.scratch region,by omega⟩,by
    unfold buffers; omega⟩

structure Bank (a : Invocation os) (m : Bytes) : Prop where
  spill : Spill (saveBase a.b) (saved a) m
  savedCount : wordAt m (frameBase a.b) = BitVec.ofNat 64 a.x.request.count

structure Held (a : Invocation os) (s : Cpu) : Prop where
  bank : Bank a (bytes s.mem)
  state : s.regs.rbx = a.b.state
  msg : s.regs.r13 = a.b.msg
  slot : s.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot
  tls : s.regs.rbp = a.b.state + BitVec.ofNat 64 a.x.request.transcript
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15


theorem Held.base {off : Nat} (c : Held a s) (pc : At a s off)
    (sp : s.regs.rsp = frameBase a.b) :
    Base a s off :=
  ⟨pc,sp,c.bank.spill,c.ambient,c.r14,c.r15⟩

structure InCall (a : Invocation os) (s : Cpu) : Prop where
  ready : AllocReady a s
  stage : Staged os.profile a.b (bytes s.mem) a.x.arena
  held : Held a s

end Quic.CryptoOut.X86_64
