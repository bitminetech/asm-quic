import Proofs.QuicStreamOutPutArea
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86PutRun

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)
open Quic.TPWrite.X86_64 (read_word)

variable {k : Field}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure AtPut {os : OS} (a : Invocation os) (k : Field) (s : Cpu) : Prop where
  framed : Framed a s
  value : Quic.StreamFree.Registered.wordAt (bytes s.mem) (Field.input os.profile a.b) = (k.number a.b.q).toBitVec
  available : Quic.StreamFree.Registered.wordAt (bytes s.mem) (Field.cap os.profile a.b) = 8

  pc : s.rip = a.b.child .varint
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  arg : s.regs.rdi = Field.input os.profile a.b
  cap : s.regs.rsi = Field.cap os.profile a.b
  out : s.regs.rdx = Field.out os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (k.site os.profile))

theorem AtPut.data (h : AtPut a k s) (e : Loaded l a) :
    Vput.X86_64.value s = (k.number a.b.q).toBitVec ∧ Vput.X86_64.available s = 8 := by
  rw [Vput.X86_64.value,Vput.X86_64.available,h.arg,h.cap,read_word _ _ (Field.inputValid e.geometry),
    read_word _ _ (Field.capValid e.geometry)]
  exact ⟨h.value,h.available⟩

theorem AtPut.image (h : AtPut a k s) (z : PutImage a) :
    Vput.X86_64.memoryImage (a.b.child .varint) s.mem = Vput.X86_64.bytes := by
  apply z.image
  · intro x hit
    have eq := h.framed.outside x (z.protectedData x hit)
    exact congrArg UInt8.toBitVec ((bytes_address s.mem x).symm.trans
      (eq.trans (bytes_address a.initial.mem x)))

theorem AtPut.core (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    Vput.X86_64.Entry (a.calls (k.site os.profile)).actualEntry s := by
  have g := e.geometry
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  have code := z.valid
  have apart : (Region.mk (Field.out os.profile a.b) 16).Disjoint (putCode a.b) :=
    fun _ hit => z.stack _ (submem (Field.outStack g) hit)
  have lt : (Vput.X86_64.value s).toNat < 2^62 := by
    rw [(h.data e).1]
    exact k.bound _
  have sp : s.regs.rsp.toNat % 16 = 8 := by
    rw [h.sp,childSP,g.nested_aligned,stack]
  rw [e.bound.child k]

  have ret : (Region.mk (childSP os.profile a.b) 8).Valid ∧
      (Region.mk (childSP os.profile a.b) 8).Disjoint ⟨Field.out os.profile a.b,16⟩ := by
    rw [← stack]
    exact ⟨subvalid g.stack g.childStack,Field.returnApart g⟩
  refine ⟨h.live,h.pc,h.image z,?_,?_,?_,?_,code,?_,?_,?_,?_,?_,?_,?_,sp,lt,?_,?_⟩ <;>
    (first | rw [h.link] | try simp only [h.arg,h.cap,h.out,h.sp])
  · exact (Field.inputValid g)
  · exact (Field.capValid g)
  · exact (Field.outValid g)
  · exact ret.1
  · exact (Field.inputApart g)
  · exact (Field.capApart g)
  · exact ret.2
  · exact fun x a b => apart x b a
  · exact (Field.inputAlign g)
  · exact (Field.capAlign g)
  · exact (Field.outAlign g)
  · intro off ho
    have lt : off < Vput.X86_64.bytes.length := by
      have all : ∀ j ∈ Vput.X86_64.sites, j < Vput.X86_64.bytes.length := by decide +kernel
      exact all off ho
    exact (z.executable _ (offset_in z.valid (a := a.b.child .varint)
      (w := Vput.X86_64.bytes.length) (by simp [HeapAlloc.Registered.inside,putCode]) lt)).2
  · exact (e.executable _ (e.bound.resume g k).1).2

theorem AtPut.granted (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    PutLoaded os (a.calls (k.site os.profile)) s := by
  have core := h.core e z
  have img : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [eq]
    exact (Framed.text e h.framed).wrapper

  obtain ⟨link,span⟩ := e.bound.linked e.geometry k img
  have valid := subvalid e.geometry.code span
  have apart := Field.outCode e.geometry span
  rw [← h.out] at apart
  have ret := h.link

  cases os <;> exact ⟨core,link,core.stackAligned,ret,valid,apart⟩

end Quic.StreamOut.X86_64
