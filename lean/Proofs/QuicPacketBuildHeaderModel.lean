import Expected.QuicPacketBuildFrameStart
import Proofs.QuicPacketBuildStamped

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

open Quic.AppFrames.Registered (byteView)

structure Selected (b : Buffers) (m : Bytes) (xs : List UInt8) (gap : Nat) : Prop where
  headerEq : PacketBuild.header (readRequest b m) = completeHeader b xs gap
  cursor : frameStart b xs gap = payloadStart b

theorem retryLength (b : Buffers) (m : Bytes) : (readRequest b m).retry.length = retryCount b := by
  simp only [readRequest,request,Request.retry,retryCount]
  split <;> simp [StreamRead.snapshot]

theorem retryData (b : Buffers) (m : Bytes) : (tokenMove b).data m = (readRequest b m).retry := by
  simp only [tokenMove,retryMove,Transfer.data,readRequest,request,Request.retry,StreamRead.snapshot]
  split <;> rfl

theorem budgetEq (b : Buffers) (m : Bytes) :
    1161 - (readRequest b m).frames.start - (readRequest b m).destination.length = retryBudget b := by
  simp only [readRequest,request,frames,StreamRead.snapshot,List.length_map,List.length_range,retryBudget]

theorem longModel (g : Geometry p b) (m : Bytes) :
    longHeader (readRequest b m) = longBytes b m :=
  (longBytes_eq (w := wordAt m) (d := byteView m) g (fun _ => rfl) rfl).symm

theorem pnModel (b : Buffers) (m : Bytes) :
    numberBytes (readRequest b m) = pnBytes b := (pnBytes_eq b).symm

theorem selectedShort (m : Bytes) (short : b.space = 2) :
    Selected b m (shortBytes b m) 0 := by
  constructor
  · have eq : (readRequest b m).frames.space = 2 := short
    rw [PacketBuild.header,if_pos eq,pnModel]
    exact congrArg (fun ws => Header.mk ws 0 (pnBytes b) true)
      (shortBytes_eq b m (wordAt m) (d := byteView m) (fun _ => rfl)).symm
  · rw [frameStart,sizeWithPN,shortBytes_size,payloadStart]
    simp only [if_pos short,Nat.add_zero,Nat.add_assoc]

theorem selectedLong (g : Geometry p b) (m : Bytes) (long : b.space ≠ 2) (hs : b.space ≠ 0) :
    Selected b m (longBytes b m) 2 := by
  constructor
  · have a : (readRequest b m).frames.space ≠ 2 := long
    have c : (readRequest b m).frames.space ≠ 0 := hs
    rw [PacketBuild.header,if_neg a,if_neg c,pnModel,longModel g]
    rfl
  · simp only [frameStart,sizeWithPN,longBytes_size,payloadStart,if_neg long,if_neg hs,Nat.add_assoc]

theorem selectedInitial (g : Geometry p b) (m : Bytes) (init : b.space = 0)
    (fit : retryCount b ≤ retryBudget b) :
    Selected b m (initialBytes b m) 2 := by
  have long : b.space ≠ 2 := by omega
  have a : (readRequest b m).frames.space ≠ 2 := long
  have c : (readRequest b m).frames.space = 0 := init
  constructor
  · have ok : (readRequest b m).retry.length ≤ 1161 - (readRequest b m).frames.start -
        (readRequest b m).destination.length := by rw [retryLength,budgetEq];exact fit
    rw [PacketBuild.header,if_neg a,if_pos c,dif_pos ok]
    have eq (proof : (UInt64.ofNat (readRequest b m).retry.length).toNat < 2^62) :
        Vput.encode (UInt64.ofNat (readRequest b m).retry.length) proof = VarField.retry.encoded b := by
      unfold VarField.encoded
      congr 1
      rw [retryLength,VarField.exactNumber fit]
    simp only [pnModel,longModel g,eq,completeHeader,initialBytes,sizedBytes,retryData,List.append_assoc]
  · simp only [frameStart,sizeWithPN,initialBytes_size,payloadStart,if_neg long,if_pos init,
      sizedPos,retryWidth fit,retryCount,Nat.add_assoc]
    rfl

theorem selectedBlocked (g : Geometry p b) (m : Bytes) (init : b.space = 0)
    (blocked : retryBudget b < retryCount b) :
    PacketBuild.header (readRequest b m) = ⟨longBytes b m,0,[],false⟩ := by
  have a : (readRequest b m).frames.space ≠ 2 := show b.space ≠ 2 by omega
  have c : (readRequest b m).frames.space = 0 := init
  have bad : ¬ (readRequest b m).retry.length ≤ 1161 - (readRequest b m).frames.start -
      (readRequest b m).destination.length := by rw [retryLength,budgetEq];omega
  rw [PacketBuild.header,if_neg a,if_pos c,dif_neg bad,longModel g]

end Quic.PacketBuild.Registered
