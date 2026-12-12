import Reference.QuicAppPending

namespace Quic.Expected.AppPending
open Quic.Reference.AppPending

abbrev ByteMemory := Word → BitVec 8

def read64 (mem : ByteMemory) (atAddr : Word) : Word :=
  (List.range 8).foldl (fun word i =>
    word ||| ((mem (atAddr + BitVec.ofNat 64 i)).zeroExtend 64 <<< (i * 8))) 0

theorem read64_end_bytes :
    read64 (fun address => if address = 0 then 0xab else if address = 7 then 0xcd else 0) 0 =
      0xcd000000000000ab := by
  decide +kernel

def connectionAddress (mem : ByteMemory) (state offset : Word) : Word :=
  state + read64 mem offset

def connection (mem : ByteMemory) (addr : Word) : Connection where
  state := read64 mem (addr + 8)
  keys := read64 mem (addr + 1336)
  flags := read64 mem (addr + 72)
  retire := read64 mem (addr + 224)
  sent := read64 mem (addr + 2120)
  limit := read64 mem (addr + 2112)

def slotAddress (table index : Word) : Word := table + index * 352

def stream (mem : ByteMemory) (addr : Word) : Stream where
  id := read64 mem (addr + 32)
  flags := read64 mem (addr + 48)
  lost := read64 mem (addr + 128)
  sent := read64 mem (addr + 104)
  written := read64 mem (addr + 96)
  limit := read64 mem (addr + 120)

inductive Slots (mem : ByteMemory) (table : Word) : Word → List Word → Prop
  | end : Slots mem table noSlot []
  | next {index tail} : index ≠ noSlot →
    Slots mem table (read64 mem (slotAddress table index + 24)) tail →
    Slots mem table index (index :: tail)

def tableAddress (mem : ByteMemory) (state : Word) : Word := state + read64 mem (state + 928)

/-- Caller supplies a well-formed state layout and a finite, owned linked list.
The address-space bounds and buffer permission model are supplied by the ISA bridge. -/
def expected (mem : ByteMemory) (state offset mode : Word) (slots : List Word) : Word :=
  let addr := connectionAddress mem state offset
  let table := tableAddress mem state
  if pending (connection mem addr) (slots.map (stream mem ∘ slotAddress table))
      (read64 mem mode) then 1 else 0

def write64 (mem : ByteMemory) (output word : Word) : ByteMemory := fun addr =>
  if (addr - output).toNat < 8 then
    (word >>> ((addr - output).toNat * 8)).truncate 8
  else mem addr

def Outcome (before after : ByteMemory) (state offset mode output status : Word)
    (slots : List Word) : Prop :=
  status = 0 ∧ after = write64 before output (expected before state offset mode slots)

end Quic.Expected.AppPending
