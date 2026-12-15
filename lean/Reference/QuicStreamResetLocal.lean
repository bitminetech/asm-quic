import Reference.QuicStreamDrop

namespace Quic.StreamResetLocal
open Quic.HeapAlloc

/-- Local stream bookkeeping from the stream requirements and state layout.
    The code is recorded on every request, including repeated resets. -/
def codeField (stream : Nat) := stream + 64
def flags (m : Bytes) (stream : Nat) := BitVec.ofNat 64 (readLE m (StreamDrop.flagsField stream) 8)
def already (m : Bytes) (stream : Nat) := (flags m stream).getLsbD 11
def recordCode (stream code : Nat) : Write := ⟨codeField stream,8,code⟩

/-- Set RESET, RESET_SEND and TOLD_RESET. Only a receiver that was open
    needs a new STOP_SENDING. Clear both pending notification bits. -/
def resetFlags (f : BitVec 64) : BitVec 64 :=
  let base := f ||| (2048 ||| 512 ||| 16384)
  let both := if f.getLsbD 8 then base else base ||| (1024 ||| 256)
  both &&& ~~~(4 ||| 8)

def recordFlags (m : Bytes) (stream : Nat) : Write :=
  ⟨StreamDrop.flagsField stream,8,(resetFlags (flags m stream)).toNat⟩

def updated (m : Bytes) (stream code : Nat) :=
  (recordFlags m stream).apply ((recordCode stream code).apply m)

def Result (n stream code : Nat) (m : Bytes) (tx rx : List Nat) (final : Bytes) : Prop :=
  if already m stream then final = (recordCode stream code).apply m
  else StreamDrop.Result n stream (updated m stream code) tx rx final

def retired (m : Bytes) (stream : Nat) (tx rx : List Nat) :=
  if already m stream then [] else tx ++ rx

def status : BitVec 64 := 0

end Quic.StreamResetLocal
