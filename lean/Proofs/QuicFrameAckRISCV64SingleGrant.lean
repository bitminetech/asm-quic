import Proofs.QuicFrameAckRISCV64SingleTrace
noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

structure SingleReady (a : Invocation) (t : RAMMachine)
    (wire : Wire) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .single)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (resume a.b .first)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  input : HasWord t 10 (a.b.slot .linuxRV)
  capacity : HasWord t 11 (arg .linuxRV a.b 8)
  output : HasWord t 12 (arg .linuxRV a.b 16)
  size : mappedBytes (mapping a t) (arg .linuxRV a.b 8) 8 = count wire
  data : Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) (window wire)

structure SingleConfig where
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  status : BitVec 64
  mode : SATPMode

def singleContext (a : Invocation) (s : RAMMachine) (d : SingleConfig) :
    Quic.Vget.RISCV64.Context where
  mapping := mapping a s
  footprint := a.footprint
  scope := d.scope
  initial := s
  base := a.b.child .single
  input := a.b.slot .linuxRV
  capacity := arg .linuxRV a.b 8
  output := arg .linuxRV a.b 16
  physical := a.physical (arg .linuxRV a.b 16)
  target := resume a.b .first
  stack := a.b.fp .linuxRV
  upper := 0x0013
  status := d.status
  mode := d.mode

structure SingleGrant (a : Invocation) : Prop where
  apart : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .single,Quic.Vget.RISCV64.imageBytes.length⟩
  padded : (Quic.Baseline.Region.mk (a.b.child .single) (Quic.Vget.RISCV64.imageBytes.length + 2)).Valid
  separate : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .single,Quic.Vget.RISCV64.imageBytes.length + 2⟩
  contiguous : ∀ i < 16, a.physical (relativeAddress (arg .linuxRV a.b 16) i) =
    relativeAddress (a.physical (arg .linuxRV a.b 16)) i
  available : ∀ s, CallFrame a s → ∃ d : SingleConfig,
    Decoder.Environment (singleContext a s d) ∧
    ∀ v n, inside (a.b.scratch .linuxRV) v n → 0 < n → n ≤ 8 → d.scope v n (.Load .Data)

theorem SingleReady.entry (h : SingleReady a s wire) (e : Loaded l a)
    (z : SingleGrant a) : ∃ d, Quic.Vget.RISCV64.Entry (singleContext a s d) := by
  obtain ⟨d,env,read⟩ := z.available s h.frame
  have bound : (Quic.Vget.RISCV64.available (singleContext a s d)).toNat ≤ 8 := by
    change (mappedBytes (mapping a s) (arg .linuxRV a.b 8) 8).toNat ≤ 8
    rw [h.size,count_eq,copy_size];omega
  exact ⟨d,Decoder.entry e.geometry env h.pc h.returning h.input h.capacity h.output h.sp
    rfl rfl rfl rfl bound z.apart read⟩

theorem singleBase (e : Loaded l a) :
    a.b.child .single = (a.calls (leafCall .linuxRV)).actualEntry := by
  have child := e.located.child (leafCall .linuxRV)
  rw [show (callSite (leafCall .linuxRV)).kind = .single by rfl] at child
  exact child

theorem CallFrame.reader (h : CallFrame a s) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have keep := h.ram _ (e.protectedCode _ (.inl (e.geometry.site (d := i) hi)))
  exact (congrArg (fun x : Option (BitVec 8) => x.getD 0) keep.symm).trans (e.wrapper i hi)

theorem SingleReady.certify (h : SingleReady a s wire)
    (e : Loaded l a) (z : SingleGrant a) :
    ∃ d, Quic.Vget.RISCV64.LoadedEntry .linux (a.calls (leafCall .linuxRV)) (singleContext a s d) := by
  obtain ⟨d,core⟩ := h.entry e z
  have aligned : (a.b.child .single).toNat % 4 = 0 := by
    rw [singleBase e,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have link : Vget.Registered.LinkedCall .linuxRV (a.calls (leafCall .linuxRV))
      (mappedRead a.physical s) (arg .linuxRV a.b 16) := by
    exact singleBinding e.geometry e.incoming.1 e.link e.located (h.frame.reader e)
  exact ⟨d,core,singleBase e,aligned,z.padded,(e.geometry.decoderCode z.padded z.separate).1,
    rfl,link,(resume_eq e .first)⟩

end Quic.FrameAck.RISCV64
