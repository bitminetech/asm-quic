import Expected.QuicHeapRoomImages
import Reference.QuicHeapRoom

namespace Quic.HeapRoom.Registered
open Quic.Baseline Quic.Put24.Contract

def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

private def signed (width value : Nat) : Int :=
  if value < 2 ^ (width - 1) then value else (value : Int) - 2 ^ width

def directDisplacement (p : Profile) (bytes : List UInt8) : Option Int :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if bytes.length = 5 && bytes.head! == 0xe8 then
      some (5 + signed 32 (littleEndian bytes.tail)) else none
  | .linuxArm | .windowsArm | .macosArm =>
    let word := littleEndian bytes
    if bytes.length = 4 && word >>> 26 == 0x25 then
      some (4 * signed 26 (word &&& 0x3ffffff)) else none
  | .linuxRV =>
    let word := littleEndian bytes
    let immediate := ((word >>> 31) <<< 20) ||| (((word >>> 12) &&& 255) <<< 12) |||
      (((word >>> 20) &&& 1) <<< 11) ||| (((word >>> 21) &&& 1023) <<< 1)
    if bytes.length = 4 && word &&& 0xfff == 0xef then some (signed 21 immediate) else none

structure Setup where
  sent : Nat
  header : Nat
  capacity : Nat
  deriving DecidableEq

structure Resume where
  capacity : Nat
  shift : Nat
  bytes : Nat
  deriving DecidableEq

def decodeSetup (p : Profile) (bytes : List UInt8) : Option Setup :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | [0x48,0x89,0x83,a,b,c,d,0x49,0x8d,0x7c,0x07,h,0x48,0x8d,0xb3,e,f,g,k] =>
      if d.toNat < 128 && k.toNat < 128 && 128 ≤ h.toNat then
        some ⟨littleEndian [a,b,c,d], 256 - h.toNat, littleEndian [e,f,g,k]⟩
      else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let store := littleEndian (bytes.take 4)
    let add := littleEndian ((bytes.drop 4).take 4)
    let sub := littleEndian ((bytes.drop 8).take 4)
    let out := littleEndian (bytes.drop 12)
    if bytes.length = 16 && store &&& 0xffc003ff == 0xf9000260 && add == 0x8b000360 &&
        sub &&& 0xffc003ff == 0xd1000000 && out &&& 0xffc003ff == 0x91000261 then
      some ⟨8 * ((store >>> 10) &&& 4095), (sub >>> 10) &&& 4095, (out >>> 10) &&& 4095⟩
    else none
  | .linuxRV =>
    let base := littleEndian (bytes.take 4)
    let store := littleEndian ((bytes.drop 4).take 4)
    let add := littleEndian ((bytes.drop 8).take 2)
    let sub := littleEndian ((bytes.drop 10).take 2)
    let baseOut := littleEndian ((bytes.drop 12).take 4)
    let out := littleEndian (bytes.drop 16)
    if bytes.length = 20 && base == 0x7ff48f93 && store &&& 0x01fff07f == 0x00afb023 &&
        add == 0x9566 && sub &&& 0xef83 == 0x0501 && (sub >>> 12) &&& 1 == 1 &&
        baseOut == 0x7ff48593 && out &&& 0x000fffff == 0x00058593 && out >>> 31 == 0 then
      some ⟨2047 + ((store >>> 25) <<< 5) + ((store >>> 7) &&& 31),
        32 - ((sub >>> 2) &&& 31), 2047 + (out >>> 20)⟩
    else none

def decodeResume (p : Profile) (bytes : List UInt8) : Option Resume :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | [0x48,0x8b,0x83,a,b,c,d,0x48,0xc1,0xe8,n,0x48,0x89,0x83,e,f,g,h] =>
      if [a,b,c,d] == [e,f,g,h] && d.toNat < 128 then
        some ⟨littleEndian [a,b,c,d], n.toNat % 64, 18⟩
      else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let load := littleEndian (bytes.take 4)
    let shift := littleEndian ((bytes.drop 4).take 4)
    let store := littleEndian (bytes.drop 8)
    if bytes.length = 12 && load &&& 0xffc003ff == 0xf9400260 &&
        store == load - 0x400000 && shift &&& 0xffc0ffff == 0xd340fc00 then
      some ⟨8 * ((load >>> 10) &&& 4095), (shift >>> 16) &&& 63, 12⟩
    else none
  | .linuxRV =>
    let base := littleEndian (bytes.take 4)
    let load := littleEndian ((bytes.drop 4).take 4)
    let shift := littleEndian ((bytes.drop 8).take 2)
    let baseAgain := littleEndian ((bytes.drop 10).take 4)
    let store := littleEndian (bytes.drop 14)
    let displacement := load >>> 20
    if bytes.length = 18 && base == 0x7ff48f93 && base == baseAgain &&
        load &&& 0x000fffff == 0x000fb503 && shift &&& 0xef83 == 0x8101 &&
        store &&& 0x01fff07f == 0x00afb023 &&
        displacement == ((store >>> 25) <<< 5) + ((store >>> 7) &&& 31) &&
        displacement < 2048 then
      some ⟨2047 + displacement, ((shift >>> 2) &&& 31) + 32 * ((shift >>> 12) &&& 1), 18⟩
    else none

def prepare (setup : Setup) (k : Caller) : Address × Address × (Address × Address) :=
  (k.stateBase + k.payloadOffset - BitVec.ofNat 64 setup.header,
    k.connection + BitVec.ofNat 64 setup.capacity,
    (k.connection + BitVec.ofNat 64 setup.sent, k.payloadOffset))

def continueAt (resume : Resume) (pc connection : Address) (readWord : Address → Address) :
    Address × (Address × Address) :=
  let destination := connection + BitVec.ofNat 64 resume.capacity
  (pc + BitVec.ofNat 64 resume.bytes, (destination, readWord destination >>> resume.shift))

def RosterExpected : Prop :=
  ∀ p site, site ∈ incoming p →
    directDisplacement p site.call = some (-(Int.ofNat site.offset)) ∧
    decodeSetup p site.setup = some ⟨sentOffset, headerBytes, capacityOffset⟩ ∧
    decodeResume p site.continuation = some ⟨capacityOffset, 7, site.continuation.length⟩

def ContinueExpected : Prop :=
  ∀ (p : Profile) (load : Load p) byte executable order output (caller : Caller)
    (orderValue : BitVec 32) readWord,
    LinkedCall p load byte executable order output caller →
    readWord output = result orderValue → ValidOrder orderValue →
    ∃ site ∈ incoming p, ∃ setup resume,
      load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      decodeSetup p site.setup = some setup ∧
      decodeResume p site.continuation = some resume ∧
      prepare setup caller = (order, output, (caller.connection + BitVec.ofNat 64 sentOffset, caller.payloadOffset)) ∧
      continueAt resume (load.actualCall + BitVec.ofNat 64 p.callLength) caller.connection readWord =
        (load.actualCall + BitVec.ofNat 64 (p.callLength + site.continuation.length),
         (output, BitVec.ofNat 64 (room orderValue / sentRecordBytes)))

end Quic.HeapRoom.Registered
