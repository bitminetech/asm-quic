import Expected.QuicStreamFindImages

namespace Quic.StreamFind

open Quic.Put24.Contract (Profile)

private def le (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

private def signed (width value : Nat) : Int :=
  if value < 2 ^ (width - 1) then Int.ofNat value else (value : Int) - 2 ^ width

def directCallTarget (p : Profile) (site : CallSite) : Option Int :=
  let bytes := site.instruction
  let word := le bytes
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if bytes.length = 5 && bytes.head! == 0xe8 then
      some (Int.ofNat site.address + 5 + signed 32 (le bytes.tail)) else none
  | .linuxArm | .windowsArm | .macosArm =>
    if bytes.length = 4 && word >>> 26 == 0x25 then
      some (Int.ofNat site.address + 4 * signed 26 (word &&& 0x3ffffff)) else none
  | .linuxRV =>
    let immediate := ((word >>> 31) <<< 20) ||| (((word >>> 12) &&& 255) <<< 12) |||
      (((word >>> 20) &&& 1) <<< 11) ||| (((word >>> 21) &&& 1023) <<< 1)
    if bytes.length = 4 && word &&& 0xfff == 0xef then
      some (Int.ofNat site.address + signed 21 immediate) else none

theorem inbound_targets : CallRosterExpected directCallTarget := by
  intro profile site member
  cases profile <;> simp only [inbound, List.mem_cons, List.mem_nil_iff, or_false] at member <;>
    rcases member with rfl | rfl <;> decide

def branchTarget (p : Profile) (offset : Nat) : Option Int :=
  let bytes := (image p).drop offset
  let word := le (bytes.take 4)
  let pc := Int.ofNat offset
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | opcode :: delta :: _ =>
      if opcode == 0x74 || opcode == 0xeb then some (pc + 2 + signed 8 delta.toNat) else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    if word &&& 0xff00001f == 0x54000000 then
      some (pc + 4 * signed 19 ((word >>> 5) &&& 0x7ffff))
    else if word >>> 26 == 0x5 then
      some (pc + 4 * signed 26 (word &&& 0x3ffffff))
    else none
  | .linuxRV =>
    if word &&& 0x707f == 0x63 then
      let immediate := ((word >>> 31) <<< 12) ||| (((word >>> 7) &&& 1) <<< 11) |||
        (((word >>> 25) &&& 63) <<< 5) ||| (((word >>> 8) &&& 15) <<< 1)
      some (pc + signed 13 immediate)
    else if word &&& 0xe003 == 0xa001 then
      let immediate := (((word >>> 12) &&& 1) <<< 11) ||| (((word >>> 11) &&& 1) <<< 4) |||
        (((word >>> 9) &&& 3) <<< 8) ||| (((word >>> 8) &&& 1) <<< 10) |||
        (((word >>> 7) &&& 1) <<< 6) ||| (((word >>> 6) &&& 1) <<< 7) |||
        (((word >>> 3) &&& 7) <<< 1) ||| (((word >>> 2) &&& 1) <<< 5)
      some (pc + signed 12 immediate)
    else none

def branchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 => [(17,45),(37,45),(43,13)]
  | .linuxArm | .windowsArm | .macosArm => [(20,52),(40,52),(48,16)]
  | .linuxRV => [(16,44),(34,44),(42,16)]

theorem branch_targets (profile : Profile) (site : Nat × Nat)
    (member : site ∈ branchSites profile) : branchTarget profile site.1 = some site.2 := by
  cases profile <;>
    simp only [branchSites, List.mem_cons, List.mem_nil_iff, or_false] at member <;>
    rcases member with rfl | rfl | rfl <;> decide

end Quic.StreamFind
