import Proofs.QuicRefLostCrypto
import Proofs.QuicRefLostX86SpaceFound
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (readLE)

def spacePtr (a : Invocation os) := connection a + spaceWord a
def flagsWord (a : Invocation os) := readWord (arena a a.initial) (req a).spaceBase
def sentWord (a : Invocation os) := readWord (arena a a.initial) ((req a).spaceBase+384)
def discarded (a : Invocation os) := (flagsWord a).getLsbD 2
def retryAt (a : Invocation os) := (packet a).first
def rewind (a : Invocation os) := if retryAt a < sentWord a then retryAt a else sentWord a

theorem flags_field (a : Invocation os) :
    Field (buffers a) (spacePtr a) (req a).spaceBase := a.input.space_fields.1
theorem sent_field (a : Invocation os) :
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

structure Crypto (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  ptr : s.regs.rax = spacePtr a

theorem Crypto.view (h : Crypto a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

theorem Crypto.start (h : Crypto a s) (e : Loaded l a) :
    s.mem.readSize .q (frameRef a + 8) = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  rw [read_arena s.mem e.geometry.stateValid room,StreamAdvance.wordNat]
  exact StreamDrop.readLE_agree fun j hj => h.view e _ (by omega)

theorem Crypto.flags (h : Crypto a s) (e : Loaded l a) :
    s.mem.readSize .q (spacePtr a) = flagsWord a := by
  rw [(flags_field a).pos,state_read64 (h.view e) e (flags_field a).fit]
  unfold flagsWord
  rw [← StreamAdvance.wordNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Crypto.sent (h : Crypto a s) (e : Loaded l a) :
    s.mem.readSize .q (spacePtr a+384) = sentWord a := by
  rw [(sent_field a).pos,state_read64 (h.view e) e (sent_field a).fit]
  unfold sentWord
  rw [← StreamAdvance.wordNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.RefLost.X86_64
