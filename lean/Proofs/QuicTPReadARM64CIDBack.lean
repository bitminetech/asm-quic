import Proofs.QuicTPReadARM64CIDCertify
import Proofs.QuicCidIsARM64Baseline

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



structure CIDBack (a : Invocation os) (t : Arm64.State) (off : Nat)
    (cur last : Address) (wire : Wire) (q : Pending) (yes : Bool) : Prop where
  loop : LoopAt a t off cur wire q
  finish : reg t 26 = last
  result : wordAt (bytes t.mem) (cell os.profile a.b 152) = if yes then 1 else 0

theorem CIDArrived.back (h : CIDArrived a s k cur last wire v q) (e : Loaded l a)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20)
    (pc : t.pc = cidResume k a.b) (live : t.status = .Running)
    (frame : Quic.Equal.ARM64.Frame s t) (mem : Quic.CidIs.ARM64.visibleMemory s t) :
    CIDBack a t (cidOffset k+4) cur last wire q (matchesID (k.expected (peerContext a)) v) := by
  let result : Address := if matchesID (k.expected (peerContext a)) v then 1 else 0
  have g := e.geometry
  obtain ⟨count,size,value⟩ := h.operands e allowed small
  have ptr : s.readReg64 .x0 = a.b.slot os.profile := h.ptr
  have recPtr : s.readReg64 .x2 = Quic.Equal.address a.b.connection k.offset := h.record
  have out : s.readReg64 .x3 = cell os.profile a.b (resultOffset os.profile) := h.output
  rw [Quic.CidIs.ARM64.visibleMemory,count,size,ptr,recPtr,out,value] at mem
  obtain ⟨f,store⟩ := store_at (s := s) (t := t) (w := result) e h.frame (.inr g.cidOutput) mem
  rw [show resultOffset os.profile = 152 by cases os <;> rfl] at store
  obtain ⟨after,answer⟩ := h.mem.spill g (d := 152) (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have sp : t.sp = s.sp := by
    have eq := congrArg Arm64.State.sp frame.2
    exact eq
  have vec : t.vregs = s.vregs := by
    have eq := congrArg Arm64.State.vregs frame.2
    exact eq
  exact ⟨⟨f,live,pc,sp.trans h.sp,(frame.1 19 (by decide)).trans h.conn,
    (frame.1 21 (by decide)).trans h.cursor,(frame.1 22 (by decide)).trans h.stop,
    (frame.1 23 (by decide)).trans h.seen,⟨vec.trans h.ambient.1,
      (frame.1 18 (by decide)).trans h.ambient.2⟩,after⟩,(frame.1 26 (by decide)).trans h.finish,answer⟩

end Quic.TPRead.ARM64
