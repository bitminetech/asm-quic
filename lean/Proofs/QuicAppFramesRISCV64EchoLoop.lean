import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64EchoIter

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.Put24.Contract (Profile)
variable {start i n : Nat}



theorem echoLoop (e : Loaded l a) (h : EchoAt l a s (echoPC n) start i n)
    {w : Address} (data : wordAt (bytes a s) (a.b.connection+2376) = w) :
    ∃ t, Path engine .linuxRV a.b (echoLoopLog a.b start i n) s t ∧
      EchoAt l a t 234 start 8 0 ∧
      Placed (bytes a s) (bytes a t) (a.b.atByte (start + 1 + i)) ((echoBytes w).drop i) ∧
      Scoped .linuxRV a.b (echoLoopLog a.b start i n) := by
  have g := e.geometry
  induction n generalizing s i with
  | zero =>
    have eq : i = 8 := h.remaining
    subst i
    rw [List.drop_eq_nil_of_le (by simp)]
    exact ⟨s,.nil _,h,.nil _ _,.empty⟩
  | succ n ih =>
    have hit : i < 8 := by have := h.remaining;omega
    have reach := h.fit
    obtain ⟨u,step,next,put⟩ := echoIter e h
    have enough : start + 1 + i + 1 ≤ a.b.q.room := by omega
    have same : wordAt (bytes a u) (a.b.connection+2376) = w := by
      refine (sameWord g.state g.echoRead ?_).trans data
      intro v hv
      exact g.outsideWire (n := start + 1 + i) (xs := [bytes a s (echoSource a.b i).toNat]) enough put.single v
        ((List.pairwise_cons.mp g.apart).1 a.b.wire (by simp) v hv)
    obtain ⟨t,path,last,wrote,scope⟩ := ih next same
    refine ⟨t,step.append path,last,?_,(echoStepScope e reach hit).append scope⟩
    have valid := subvalid g.state g.echoRead
    have eq : bytes a s (echoSource a.b i).toNat = UInt8.ofBitVec (AddRef.littleEndianByte w i) :=
      echoLoad valid data i hit
    have idx : i < (echoBytes w).length := by rw [echoLength];exact hit
    rw [List.drop_eq_getElem_cons idx,echoGet,← eq]
    change Placed _ _ (a.b.atByte (start + 1 + i))
      ([bytes a s (echoSource a.b i).toNat] ++ (echoBytes w).drop (i+1))
    apply placedAppend g (n := start + 1 + i) put.single
    · exact wrote
    · simp only [List.length_cons,List.length_nil,List.length_drop,echoLength]
      omega

end Quic.AppFrames.RISCV64
