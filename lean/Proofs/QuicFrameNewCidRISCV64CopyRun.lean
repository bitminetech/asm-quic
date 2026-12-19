import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64CopyTest

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

variable {h : Prefix} {d : Controls} {id src dst n : Nat} {m : Bytes}

def idRunLog (p : Buffers) (src dst : Nat) : Nat → List Event
  | 0 => []
  | i+1 => idRunLog p src dst i ++ idByteLog p src dst i ++ idTestLog p

theorem idRun (e : Loaded load a) (pkt : PacketSame a.b m (original a))
    (input : src+n ≤ a.b.stop) (output : dst+n ≤ 2520)
    (pos : 0 < n) (small : n ≤ 20)
    (q : Moving a h d id m src dst n 0 s) (pc : At (a := a) load s 390) :
    ∃ t, Runs a (idRunLog a.b src dst n) s t ∧
      Moving a h d id (copied a.b (original a) m src dst n) src dst n n t ∧
      At (a := a) load t 412 := by
  have part (i : Nat) (le : i ≤ n) :
      ∃ t, Runs a (idRunLog a.b src dst i) s t ∧
        Moving a h d id (copied a.b (original a) m src dst i) src dst n i t ∧
        At (a := a) load t (if i < n then 390 else 412) := by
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
    (q : Moving a h d id m src dst n 0 s) (pc : At (a := a) load s 422) :
    ∃ t, Runs a (tokenRunLog a.b src dst n) s t ∧
      Moving a h d id (copied a.b (original a) m src dst n) src dst n n t ∧
      At (a := a) load t 444 := by
  have part (i : Nat) (le : i ≤ n) :
      ∃ t, Runs a (tokenRunLog a.b src dst i) s t ∧
        Moving a h d id (copied a.b (original a) m src dst i) src dst n i t ∧
        At (a := a) load t (if i < n then 422 else 444) := by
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

end Quic.FrameNewCid.RISCV64
