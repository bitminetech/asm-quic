import Proofs.QuicRecordGoneEdges
import Proofs.QuicRecordGoneRISCV64Flight
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def AtSite (a : Invocation) (s : RAMMachine) (off : Nat) := s.regs.get? .PC = some (address (buffers a).entry off)

def callOffset (k : Site) := k.offset .linuxRV
def resumeOffset (k : Site) := k.resume .linuxRV
def childEntry (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (k.target .linuxRV)
def linkPC (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (resumeOffset k)

theorem destination {d : Children l} (h : Bound d p) (k : Site) :
    (d.load k).actualEntry = childEntry p k := by
  rw [h.dest]
  rfl

theorem continuation_eq {d : Children l} (h : Bound d p) (k : Site) :
    continuation (d.load k) = linkPC p k := by
  rw [h.ret]
  rfl

def launch (p : Buffers) (k : Site) (s : RAMMachine) : RAMMachine :=
  callStep p.entry (childEntry p k) (callOffset k) s

def callEvent (p : Buffers) (k : Site) : Event :=
  event p (callOffset k)

theorem launch_run (e : Loaded l a) (h : Control a s)
    (k : Site) (pc : AtSite a s (callOffset k))
    (aligned : Sail.BitVec.access (childEntry (buffers a) k) 0 = 0#1) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) ∧
    CallFrame a (launch (buffers a) k s) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  cases k with
  | ack =>
    have atSite : At (a := a) l s 178 := ⟨by rw [← base]; exact pc,h.fixed⟩
    have go := one_call e atSite (by decide) 366 rfl rfl (childEntry p .ack)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact ⟨go.1,go.2.2⟩
  | loss =>
    have atSite : At (a := a) l s 196 := ⟨by rw [← base]; exact pc,h.fixed⟩
    have go := one_call e atSite (by decide) 508 rfl rfl (childEntry p .loss)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact ⟨go.1,go.2.2⟩
  | space =>
    have atSite : At (a := a) l s 126 := ⟨by rw [← base]; exact pc,h.fixed⟩
    have go := one_call e atSite (by decide) (-2382) rfl rfl (childEntry p .space)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact ⟨go.1,go.2.2⟩

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,buffer_entry e,e.geometry.codeValid⟩

end Quic.RecordGone.RISCV64
