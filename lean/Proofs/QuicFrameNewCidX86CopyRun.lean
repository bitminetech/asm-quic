import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86CopyTest

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

variable {h : Prefix} {d : Controls} {id src dst n : Nat} {m : Bytes}

def idRunLog (p : Buffers) (src dst : Nat) : Nat → List Event
  | 0 => []
  | i+1 => idRunLog p src dst i ++ idByteLog p src dst i ++ idTestLog p

theorem idRun (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src+n ≤ a.b.stop) (output : dst+n ≤ 2520)
    (pos : 0 < n) (small : n ≤ 20)
    (q : Moving a h d id m src dst n 0 s) (pc : At a s 569) :
    ∃ t, Runs a (idRunLog a.b src dst n) s t ∧
      Moving a h d id (copied a.b (original a) m src dst n) src dst n n t ∧
      At a t 587 := by
  have part (i : Nat) (le : i ≤ n) :
      ∃ t, Runs a (idRunLog a.b src dst i) s t ∧
        Moving a h d id (copied a.b (original a) m src dst i) src dst n i t ∧
        At a t (if i < n then 569 else 587) := by
    induction i with
    | zero =>
      rw [if_pos pos]
      exact ⟨s,.nil _,q,pc⟩
    | succ i ih =>
      have lt : i < n := le
      obtain ⟨u,r,qu,pu⟩ := ih (by omega)
      rw [if_pos lt] at pu
      have same := pkt.copy e.geometry src dst i (by omega)
      obtain ⟨v,b,qv,pv⟩ := idByte e same (by omega) (by omega) qu pu
      obtain ⟨t,c,qt,pt⟩ := idTest e small lt qv pv
      exact ⟨t,(r.append b).append c,qt,pt⟩
  simpa only [Nat.lt_irrefl,if_false] using part n (Nat.le_refl _)

def tokenRunLog (p : Buffers) (src dst : Nat) : Nat → List Event
  | 0 => []
  | i+1 => tokenRunLog p src dst i ++ tokenByteLog p src dst i ++ tokenTestLog p

theorem tokenRun (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src+n ≤ a.b.stop) (output : dst+n ≤ 2520)
    (pos : 0 < n) (small : n ≤ 20)
    (q : Moving a h d id m src dst n 0 s) (pc : At a s 608) :
    ∃ t, Runs a (tokenRunLog a.b src dst n) s t ∧
      Moving a h d id (copied a.b (original a) m src dst n) src dst n n t ∧
      At a t 626 := by
  have part (i : Nat) (le : i ≤ n) :
      ∃ t, Runs a (tokenRunLog a.b src dst i) s t ∧
        Moving a h d id (copied a.b (original a) m src dst i) src dst n i t ∧
        At a t (if i < n then 608 else 626) := by
    induction i with
    | zero =>
      rw [if_pos pos]
      exact ⟨s,.nil _,q,pc⟩
    | succ i ih =>
      have lt : i < n := le
      obtain ⟨u,r,qu,pu⟩ := ih (by omega)
      rw [if_pos lt] at pu
      have same := pkt.copy e.geometry src dst i (by omega)
      obtain ⟨v,b,qv,pv⟩ := tokenByte e same (by omega) (by omega) qu pu
      obtain ⟨t,c,qt,pt⟩ := tokenTest e small lt qv pv
      exact ⟨t,(r.append b).append c,qt,pt⟩
  simpa only [Nat.lt_irrefl,if_false] using part n (Nat.le_refl _)

end Quic.FrameNewCid.X86_64
