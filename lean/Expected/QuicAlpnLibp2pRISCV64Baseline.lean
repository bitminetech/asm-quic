import Models.QuicAlpnLibp2pRISCV64

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def event (p : Public) (i : Nat) (r w : Option (Word × Nat) := none) : Access :=
  ⟨site p.entry i, (actualWidth (site p.entry i) widths[i]!), r, w⟩

def sites (p : Public) (indices : List Nat) : List Access :=
  indices.map (fun i => event p i)

def readAt (p : Public) (i off : Nat) : Access :=
  event p i (some (address p.span off, 1)) none

def store (p : Public) : List Access :=
  [event p 45 none (some (p.output, 8)), event p 46, event p 47]

def reject (p : Public) : List Access := event p 44 :: store p

def compareName (p : Public) (off index : Nat) : List UInt8 → List UInt8 → List Access
  | b :: bs, expected :: name =>
    readAt p (21 + 3 * index) (off + index) ::
      sites p [22 + 3 * index, 23 + 3 * index] ++
      if b == expected then compareName p off (index + 1) bs name else []
  | [], [] => [event p 39]
  | _, _ => []

def scanTrace (p : Public) : Nat → Nat → List UInt8 → List Access
  | fuel + 1, off, size :: rest =>
    readAt p 14 off :: event p 15 ::
    if size == 0 then reject p else
      sites p [16, 17, 18] ++
      if rest.length < size.toNat then reject p else
        sites p [19, 20] ++
        (if size == 6 then compareName p (off+1) 0 (rest.take 6) protocol else []) ++
        sites p [40, 41, 42] ++
        if size.toNat = rest.length then event p 43 :: store p
        else scanTrace p fuel (off + 1 + size.toNat) (rest.drop size.toNat)
  | _, _, _ => reject p

def trace (p : Public) : List Access :=
  event p 0 (some (p.countPointer, 8)) none :: sites p [1, 2, 3] ++
  if p.extent < 4 then reject p else
    sites p [4, 5, 6] ++ if 65535 < p.extent then reject p else
      readAt p 7 0 :: readAt p 8 1 :: sites p [9, 10, 11, 12] ++
        match p.bytes with
        | hi :: lo :: rest =>
          if uint16 hi lo = rest.length then event p 13 :: scanTrace p rest.length 2 rest
          else reject p
        | _ => reject p

def Frame (s t : State) : Prop :=
  ControlsAgree s.cpu t.cpu ∧
    {t.cpu with regs := s.cpu.regs, mem := s.cpu.mem} = s.cpu ∧
    {t with cpu := s.cpu} = s

def registered : Model .linuxRV where
  State := State
  image := bytes.map UInt8.ofBitVec
  entry := Loaded
  key := key
  run := fun l => Steps l.actualEntry (callReturn l)
  trace := trace
  before := fun s => (view s s.cpu).byteAt
  word := read
  status := fun s => reg s.cpu .x10
  abi := fun l s t => t.cpu.regs.get? .PC = some (callReturn l) ∧ Frame s t
  permissions := fun s t => t.executable = s.executable ∧ t.readable = s.readable ∧ t.physical = s.physical
  bound := fun n => 25 + 30 * (n / 2)
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.AlpnLibp2p.RISCV64
