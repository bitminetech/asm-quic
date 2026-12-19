import Proofs.QuicAckFrameRISCV64More

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}

noncomputable def rangesLog (b : Buffers) (i : Nat) (prev : Interval) (off : Nat) :
    List Interval → List (Observation CallLog)
  | [] => (guardLog b).map Observation.step
  | r :: rs =>
    (guardLog b).map Observation.step ++ pairLog b i prev r off ++
      (backLog b).map Observation.step ++
      rangesLog b (i+1) r
        (off+(Varint.encodeList (gap prev.low r)).length+(Varint.encodeList (span r)).length) rs

theorem ranges (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 432) (q : Accum a x i rs.length bs s)
    (rem : Remaining x i prev rs)
    (fit : x.start + (bs ++ moreBytes prev rs).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (rangesLog a.b i prev (x.start+bs.length) rs) s t ∧
      At (a := a) l t 610 ∧ Accum a x (i+rs.length) 0 (bs ++ moreBytes prev rs) t := by
  induction rs generalizing i prev bs s with
  | nil =>
    obtain ⟨t,d,pt,c⟩ := guardStep e p q rem.bound
    have nil : moreBytes prev [] = [] := rfl
    rw [nil,List.append_nil,rangesLog]
    exact ⟨t,Route.block d.path (guardScope e),pt,c⟩
  | cons r rs ih =>
    obtain ⟨u,d,pu,c⟩ := guardStep e p q rem.bound
    rw [nextRange,List.length_cons,if_neg (Nat.succ_ne_zero _)] at pu
    obtain ⟨w,f,pw,cw⟩ := pairStep e z h pu c rem fit
    obtain ⟨y,g,py,cy⟩ := backStep e pw cw
    have eq : bs ++ moreBytes prev (r::rs) =
        bs ++ Varint.encodeList (gap prev.low r) ++ Varint.encodeList (span r) ++ moreBytes r rs := by
      rw [more_cons];simp only [List.append_assoc]
    rw [eq] at fit
    obtain ⟨t,tail,pt,ct⟩ := ih py cy rem.next fit
    rw [List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc] at tail
    rw [eq,List.length_cons,show i + (rs.length + 1) = i+1+rs.length by omega,rangesLog]
    exact ⟨t,(((Route.block d.path (guardScope e)).append f).append
      (Route.block g.path (backScope e))).append tail,pt,ct⟩

noncomputable def buildLog (b : Buffers) {x : Input} (hv : Valid x) :=
  headerLog b hv ++ rangesLog b 0 x.first (x.start+(headerBytes hv).length) (selected x)

theorem buildFrame (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Route engine .linuxRV a.b (children a z) (buildLog a.b h.valid) s t ∧
      At (a := a) l t 610 ∧ Accum a x (selected x).length 0 (payload h.valid) t := by
  obtain ⟨u,r,pu,c⟩ := headerStep e z h p q ok
  have fit := (payload_fits h.valid ok).2.2
  rw [payload_eq] at fit
  obtain ⟨t,d,pt,y⟩ := ranges e z h pu c (remainingStart h.valid) fit
  rw [Nat.zero_add,← payload_eq] at y
  exact ⟨t,r.append d,pt,y⟩

end Quic.AckFrame.RISCV64
