import Proofs.Baseline
import Reference.QuicCrxTouches

namespace Quic.CrxTouches.Registered

open Quic.Baseline Quic.Reference.CrxTouches

abbrev Bytes := Word → BitVec 8

def read64 (mem : Bytes) (address : Word) : Word :=
  (List.range 8).foldl (fun word i =>
    word ||| ((mem (address + BitVec.ofNat 64 i)).zeroExtend 64 <<< (8 * i))) 0

def write64 (mem : Bytes) (address value : Word) : Bytes := fun a =>
  if (a - address).toNat < 8 then (value >>> (8 * (a - address).toNat)).truncate 8
  else mem a

def interval (mem : Bytes) (address : Word) : Interval :=
  ⟨read64 mem address, read64 mem (address + 8)⟩

def received (mem : Bytes) (address : Word) : List Interval :=
  (List.range (read64 mem address).toNat).map fun i =>
    interval mem (address + BitVec.ofNat 64 (8 + 16 * i))

structure Inputs where
  ranges : Word
  query : Word
  output : Word

def value (mem : Bytes) (args : Inputs) : Word :=
  result (interval mem args.query) (received mem args.ranges)

def permitted (mem : Bytes) (args : Inputs) : Prop :=
  (read64 mem args.ranges).toNat ≤ 4

def resultBytes (mem : Bytes) (args : Inputs) : Bytes :=
  write64 mem args.output (value mem args)

def PublicInputs (a b : Bytes) (args : Inputs) : Prop :=
  read64 a args.ranges = read64 b args.ranges ∧
  (∀ i, i < (read64 a args.ranges).toNat →
    interval a (args.ranges + BitVec.ofNat 64 (8 + 16 * i)) =
    interval b (args.ranges + BitVec.ofNat 64 (8 + 16 * i))) ∧
  interval a args.query = interval b args.query

end Quic.CrxTouches.Registered
