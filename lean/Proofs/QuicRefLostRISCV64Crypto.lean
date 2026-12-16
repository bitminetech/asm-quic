import Proofs.QuicRefLostCrypto
import Proofs.QuicRefLostRISCV64SpaceFound
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (readLE)

def spacePtr (a : Invocation) := connection a + spaceWord a
def flagsWord (a : Invocation) := readWord (arena a a.initial) (req a).spaceBase
def sentWord (a : Invocation) := readWord (arena a a.initial) ((req a).spaceBase+384)
def discarded (a : Invocation) := (flagsWord a).getLsbD 2
def retryAt (a : Invocation) := (packet a).first
def rewind (a : Invocation) := if retryAt a < sentWord a then retryAt a else sentWord a

theorem flags_field (a : Invocation) :
    Field (buffers a) (spacePtr a) (req a).spaceBase := a.input.space_fields.1
theorem sent_field (a : Invocation) :
    Field (buffers a) (spacePtr a+384) ((req a).spaceBase+384) := a.input.space_fields.2

theorem crypto_effect (kind : route (tag a) = .crypto) :
    update (arena a a.initial) (req a) = if discarded a then arena a a.initial else
      StreamLost.writeWord (arena a a.initial) ((req a).spaceBase+384) (rewind a) := by
  rw [update,action_for kind,perform]
  unfold discarded flagsWord
  dsimp only
  by_cases h : (readWord (arena a a.initial) (req a).spaceBase).getLsbD 2 = true
  · rw [if_pos h,if_pos h] <;> rfl
  · rw [if_neg h,if_neg h] <;> rfl

structure Crypto (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s
  ptr : HasWord s 10 (spacePtr a)

theorem Crypto.view (h : Crypto a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.stack.state e.geometry

theorem Crypto.start (h : Crypto a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (frameRef a + 8) 8 = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  obtain ⟨pos,field⟩ := frame_field e (h.view e) room (by decide)
  rw [mapped_readLE _ _ _ _ pos,field,StreamAdvance.wordNat]

theorem Crypto.flags (h : Crypto a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (spacePtr a) 8 = flagsWord a := by
  rw [(flags_field a).pos,state_read64 (h.view e) e (flags_field a).fit]
  unfold flagsWord
  rw [← StreamAdvance.wordNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Crypto.sent (h : Crypto a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (spacePtr a+384) 8 = sentWord a := by
  rw [(sent_field a).pos,state_read64 (h.view e) e (sent_field a).fit]
  unfold sentWord
  rw [← StreamAdvance.wordNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.RefLost.RISCV64
