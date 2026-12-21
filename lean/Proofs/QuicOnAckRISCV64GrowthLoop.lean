import Proofs.QuicOnAckRISCV64GrowthTrace
import Proofs.QuicOnAckGrowthRound

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}
variable {origin : RAMMachine}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count i : Nat}

theorem growthLoop (e : Loaded l a) (img : RecordImage a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children RAMMachine)
    (view : RingView a.b u ring count) (todo : Nat) (size : i + todo = count)
    (h : Indexed (origin := origin) l a q k m (growthPrefix a.b (snapshot a.b m) ring u i) z (BitVec.ofNat 64 i) s 544) :
    ∃ es nextOrigin t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest)))))) es s t ∧
      Grown rest.Log a (fun j => growthChoice a.b (snapshot a.b m) ring j
        (growthPrefix a.b (snapshot a.b m) ring u j)) ring i todo es ∧
      Sweep (origin := nextOrigin) l a q k m (growthPrefix a.b (snapshot a.b m) ring u count) z t 638 := by
  induction todo generalizing i s origin with
  | zero =>
    rw [Nat.add_zero] at size
    subst i
    obtain ⟨t,path,done⟩ := growthStop e h (view.prefix e.geometry (Nat.le_refl _) _)
    exact ⟨_,origin,t,.block path (growthGuardScope e),.stop,done⟩
  | succ n ih =>
    have ok : i < count := by omega
    obtain ⟨log,w,t,path,next,seen⟩ :=
      visitGrowth e img code y env rest h (view.prefix e.geometry (Nat.le_of_lt ok) _) ok
    obtain ⟨es,w',out,run,trace,done⟩ := ih (i := i+1) (by omega) next
    exact ⟨_,w',out,path.append run,.step seen trace,done⟩

end Quic.OnAck.RISCV64
