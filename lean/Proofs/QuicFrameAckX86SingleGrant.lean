import Proofs.QuicFrameAckX86SingleTrace
namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

structure SingleReady (a : Invocation os) (t : Cpu)
    (wire : Wire) : Prop where
  frame : Framed a t
  direction : t.flags.df = false
  live : t.ms = none
  pc : t.rip = a.b.child .single
  returning : t.mem.readSize .q t.regs.rsp = resume a.b .first
  sp : t.regs.rsp = childSP os.profile a.b
  input : Quic.Vget.X86_64.input t = a.b.slot os.profile
  capacity : Quic.Vget.X86_64.availablePtr t = arg os.profile a.b 8
  output : Quic.Vget.X86_64.output t = arg os.profile a.b 16
  size : Quic.Vget.X86_64.available t = count wire
  data : Stores t.mem.read (a.b.slot os.profile) (window wire)

structure SingleGrant (a : Invocation os) : Prop where
  code : (Quic.Baseline.Region.mk (a.b.child .single) Quic.Vget.X86_64.bytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .single,Quic.Vget.X86_64.bytes.length⟩
  canonicalCode : ∀ i < Quic.Vget.X86_64.bytes.length,
    canonical (relativeAddress (a.b.child .single) i) = true
  fixed : ∀ v, (Region.mk (a.b.child .single) Quic.Vget.X86_64.bytes.length).Contains v → untouched os.profile a.b v
  initial :
    Quic.Vget.X86_64.memoryImage (a.b.child .single) a.initial.mem = Quic.Vget.X86_64.bytes

theorem SingleGrant.image (z : SingleGrant a) (s : Cpu) (f : Framed a s) :
    Quic.Vget.X86_64.memoryImage (a.b.child .single) s.mem = Quic.Vget.X86_64.bytes := by
  refine Eq.trans ?_ z.initial
  unfold Quic.Vget.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply f
  apply untouched.notWritable
  apply z.fixed
  exact Quic.HeapAlloc.Registered.offset_in z.code ⟨Nat.le_refl _,Nat.le_refl _⟩ (List.mem_range.mp hi)

theorem SingleReady.entry (h : SingleReady a s wire) (e : Loaded l a)
    (z : SingleGrant a) :
    Quic.Vget.X86_64.Entry (a.b.child .single) s := by
  have bound : (Quic.Vget.X86_64.available s).toNat ≤ 8 := by
    rw [h.size,count_eq,copy_size];omega
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [h.returning]
    exact (e.executable _ (e.geometry.site (d := callOffset .first + 5) (by rw [Quic.FrameAck.X86_64.size os];decide))).2
  have dir := h.direction
  exact Decoder.entry e.geometry (by cases os <;> decide) h.pc h.live dir h.sp ret h.input
    h.capacity h.output bound (z.image _ h.frame) z.code z.apart z.canonicalCode
    (fun v ok => (e.writable v (.inr (.inr (.inr ok)))).2)

theorem singleBase (e : Loaded l a) :
    a.b.child .single = (a.calls (leafCall os.profile)).actualEntry := by
  have child := e.located.child (leafCall os.profile)
  rw [show (callSite (leafCall os.profile)).kind = .single by cases os <;> rfl] at child
  exact child

theorem SingleReady.certify (h : SingleReady a s wire)
    (e : Loaded l a) (z : SingleGrant a) :
    RegisteredEntry os (a.calls (leafCall os.profile)) s := by
  have core := h.entry e z
  rw [singleBase e] at core
  have ret : s.mem.readSize .q s.regs.rsp = Vget.Registered.returnPC (a.calls (leafCall os.profile)) :=
    h.returning.trans (resume_eq e .first)
  have text : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [eq]
    exact (Framed.text e h.frame).wrapper
  have link : Vget.Registered.LinkedCall os.profile (a.calls (leafCall os.profile))
      s.mem.read (Quic.Vget.X86_64.output s) := by
    rw [h.output]
    exact singleBinding e.geometry e.incoming.1 e.link e.located text
  cases os <;> exact ⟨core,link,ret⟩

end Quic.FrameAck.X86_64
