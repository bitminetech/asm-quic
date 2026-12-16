import Proofs.QuicDiscardSpaceEdges
import Proofs.QuicDiscardSpaceRISCV64Ops
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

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


theorem launch_run (e : Loaded l a) (fixed : CallFrame a s)
    (k : Site) (pc : AtSite a s (callOffset k))
    (aligned : Sail.BitVec.access (childEntry (buffers a) k) 0 = 0#1) :
    let p := buffers a
    let after := launch p k s
    Steps p.entry [observe (address p.entry (callOffset k)) (callOffset k) s] s after ∧
      after.regs.get? .PC = some (childEntry p k) ∧ CallFrame a after := by
  let p := buffers a
  have base : p.entry = l.actualEntry := congrArg Load.actualEntry e.caller
  cases k with
  | space =>
    have atSite : At (a := a) l s 42 := ⟨by rw [← base]; exact pc,fixed⟩
    have go := one_call e atSite (by decide) (-890) rfl rfl (childEntry p .space)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact go
  | records =>
    have atSite : At (a := a) l s 72 := ⟨by rw [← base]; exact pc,fixed⟩
    have go := one_call e atSite (by decide) (1624) rfl rfl (childEntry p .records)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact go
  | tx =>
    have atSite : At (a := a) l s 86 := ⟨by rw [← base]; exact pc,fixed⟩
    have go := one_call e atSite (by decide) (-33638) rfl rfl (childEntry p .tx)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact go
  | rx =>
    have atSite : At (a := a) l s 100 := ⟨by rw [← base]; exact pc,fixed⟩
    have go := one_call e atSite (by decide) (-33652) rfl rfl (childEntry p .rx)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact go
  | timer =>
    have atSite : At (a := a) l s 152 := ⟨by rw [← base]; exact pc,fixed⟩
    have go := one_call e atSite (by decide) (4008) rfl rfl (childEntry p .timer)
      (by rw [← base]; unfold address; rw [BitVec.add_assoc]; rfl) aligned
    rw [← base] at go
    exact go

end Quic.DiscardSpace.Machine.RISCV64
