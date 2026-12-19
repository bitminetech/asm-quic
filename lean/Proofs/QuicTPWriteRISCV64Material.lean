import Proofs.QuicTPWriteRISCV64Advance

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (submem subvalid subinside)

def pack (f : Nat → BitVec 8) : Address :=
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

theorem pack_at (f : Nat → BitVec 8) (j : Nat) (hj : j < 8) :
    ((pack f >>> (8 * j)).setWidth 8) = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := omega) only [pack,BitVec.getLsbD_append,BitVec.getLsbD_ushiftRight,
      hi,decide_true,Bool.true_and,if_pos,if_neg,if_true,Nat.zero_add,Nat.mul_zero] <;>
    try (congr 1; omega)

def material (a : Invocation) (d r : Address) (bs : List (BitVec 8)) : CopyMaterial :=
  ⟨⟨d,r⟩,bs,fun i => pack (fun j => bs[8 * i + j]!),fun i => a.physical (d+BitVec.ofNat 64 i)⟩

theorem material_repr (a : Invocation) (d r : Address) (bs : List (BitVec 8)) :
    CopyWordsRepresent (material a d r bs) :=
  fun i _ j hj => pack_at (fun b => bs[8 * i + b]!) j hj

def cursor (b : Buffers) (n : Nat) := temp b (112+n)
def fragment (a : Invocation) (n : Nat) (bs : List (BitVec 8)) :=
  material a (cursor a.b n) (temp a.b 168) bs

theorem fragment_area (e : Loaded l a) {n : Nat} {bs : List (BitVec 8)}
    (hn : n ≤ 16) (small : bs.length ≤ 8) (pos : 0 < bs.length) :
    CopyArea a (fragment a n bs) := by
  obtain ⟨ss,sn⟩ := e.inFrame (j := 168) (n := bs.length) (by omega) pos
  obtain ⟨dd,dn⟩ := e.inFrame (j := 112+n) (n := bs.length) (by omega) pos
  refine ⟨Nat.le_trans small (by decide),ss,dd,?_,fun _ _ => rfl,material_repr _ _ _ _⟩
  intro p hd hs
  change (Region.mk (temp a.b (112+n)) bs.length).Contains p at hd
  change (Region.mk (temp a.b 168) bs.length).Contains p at hs
  simp only [Region.Contains] at hd hs
  omega

theorem cursor_step (b : Buffers) (n j : Nat) :
    cursor b (n+j) = cursor b n + BitVec.ofNat 64 j := by
  rw [cursor,cursor,temp,temp,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

theorem wireValid {x : Address} (bound : x.toNat < 2^62) :
    0 < (stageWire x bound).length ∧ (stageWire x bound).length ≤ 8 := by
  rw [stageWire,List.length_map]
  refine ⟨?_,encodedLimit x bound⟩
  rw [Vput.encode_loopBytes,Vput.loopBytes_length]
  unfold Vput.widthClass
  split <;> try decide
  split <;> try decide
  split <;> decide

end Quic.TPWrite.RISCV64
