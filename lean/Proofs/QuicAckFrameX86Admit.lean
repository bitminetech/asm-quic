import Expected.QuicAckFrameX86Children
import Proofs.QuicAckFrameX86Bytes
import Proofs.QuicAckFrameStage
import Proofs.QuicAckFrameRoute
import Proofs.QuicVputX86_64Baseline

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure Prepared {os : OS} (a : Invocation os) (k : Fin 6) (v : Varint) (s : Cpu) : Prop where
  framed : Framed a s
  staged : Staged os.profile a.b (bytes s.mem) v

  pc : s.rip = a.b.child .put
  live : s.ms = none
  sp : s.regs.rsp = a.b.childSP os.profile
  arg : s.regs.rdi = a.b.work os.profile
  cap : s.regs.rsi = a.b.cap os.profile
  out : s.regs.rdx = a.b.out os.profile
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls k)

theorem Prepared.data (h : Prepared a k v s) (e : Loaded l a) :
    Vput.X86_64.value s = number v ∧ Vput.X86_64.available s = 8 := by
  rw [Vput.X86_64.value,Vput.X86_64.available,h.arg,h.cap,read_word _ _ e.geometry.valueCell.fit,
    read_word _ _ e.geometry.capCell.fit]
  exact ⟨h.staged.value,h.staged.available⟩

theorem Prepared.image (h : Prepared a k v s) (z : Environment a) :
    Vput.X86_64.memoryImage (a.b.child .put) s.mem = Vput.X86_64.bytes := by
  apply z.image
  · intro x hit
    exact h.framed x (fun yes => yes.elim
      (fun q => z.answer x q hit) (fun rest => rest.elim
        (fun q => z.state x q hit) (fun q => z.stack x (submem (Geometry.scratchStack _ _) q) hit)))

theorem Prepared.core (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    Vput.X86_64.Entry (a.calls k).actualEntry s := by
  have g := e.geometry
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  have valid := g.valueCell
  have cap := g.capCell
  have out := g.outCell
  have code := z.valid
  have apart : (Region.mk (a.b.out os.profile) 16).Disjoint (putCode a.b) :=
    fun _ hit => z.stack _ (submem (Geometry.inStack g.outArea) hit)
  have lt : (Vput.X86_64.value s).toNat < 2^62 := by
    rw [(h.data e).1,numberNat]
    exact v.isLt
  have sp : s.regs.rsp.toNat % 16 = 8 := by
    rw [h.sp,g.child_aligned,stack]
  rw [e.bound.child k]

  have ret : (Region.mk (a.b.childSP os.profile) 8).Valid ∧
      (Region.mk (a.b.childSP os.profile) 8).Disjoint ⟨a.b.out os.profile,16⟩ := by
    have below := g.below
    unfold writable at below
    have := g.fp_nat
    have := g.child_nat
    have := g.outNat
    have := g.work_nat
    constructor
    · simp only [Region.Valid]
      omega
    · intro x left right
      simp only [Region.Contains] at left right
      omega
  refine ⟨h.live,h.pc,h.image z,?_,?_,?_,?_,code,?_,?_,?_,?_,?_,?_,?_,sp,lt,?_,?_⟩ <;>
    (first | rw [h.link] | try simp only [h.arg,h.cap,h.out,h.sp])
  · exact valid.fit
  · exact cap.fit
  · exact g.outValid
  · exact ret.1
  · exact g.valueApart
  · exact g.capApart
  · exact ret.2
  · exact fun x a b => apart x b a
  · exact valid.aligned
  · exact cap.aligned
  · exact out.aligned
  · intro off ho
    have lt : off < Vput.X86_64.bytes.length := by
      have all : ∀ j ∈ Vput.X86_64.sites, j < Vput.X86_64.bytes.length := by decide +kernel
      exact all off ho
    exact (z.executable _ (offset_in z.valid (a := a.b.child .put)
      (w := Vput.X86_64.bytes.length) (by simp [HeapAlloc.Registered.inside,putCode]) lt)).2
  · exact (e.executable _ (e.bound.resume g k).1).2

theorem Prepared.granted (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    PutLoaded os (a.calls k) s := by
  have core := h.core e z
  have img : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [eq]
    exact (Framed.text e h.framed).wrapper

  obtain ⟨link,span⟩ := e.bound.linked e.geometry k img
  have valid := subvalid e.geometry.code span
  have apart := e.geometry.outCode span
  rw [← h.out] at apart
  have ret := h.link

  cases os <;> exact ⟨core,link,core.stackAligned,ret,valid,apart⟩

end Quic.AckFrame.X86_64
