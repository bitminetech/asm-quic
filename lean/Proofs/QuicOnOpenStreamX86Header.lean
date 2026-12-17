import Proofs.QuicOnOpenStreamX86Connect
import Proofs.QuicOnOpenStreamData

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem dword (s : Cpu) (v : Address) (fit : v.toNat + 4 ≤ 2^64) :
    (s.mem.readSize .d v).setWidth 32 = BitVec.ofNat 32 (readLE (bytes s.mem) v.toNat 4) := by
  have eq := Quic.HeapFree.X86_64.le32 s.mem v fit
  erw [eq,BitVec.ofNat_toNat]

theorem lookup_header (e : Loaded load a) (v : View (buffers a) (bytes s.mem) (original a)) :
    Slot.Registered.Agrees (lookupValues a.x) (inputs a.x (Quic.Lookup.X86_64.header s.mem a.b.state)) := by
  apply (v.transfer e.geometry e.input).headers e.geometry
  intro off fit
  let ptr := a.b.state + off
  have ok : ptr.toNat + 8 ≤ 2^64 := fit
  have four : (ptr + 4).toNat = ptr.toNat + 4 := by
    rw [BitVec.toNat_add,show (4 : Address).toNat = 4 by rfl,Nat.mod_eq_of_lt (by omega)]
  change Quic.Lookup.X86_64.header s.mem a.b.state off = rawHeader (bytes s.mem) ptr
  unfold Quic.Lookup.X86_64.header rawHeader
  rw [dword s ptr (by omega),dword s (ptr+4) (by omega),four]

theorem lookup_words (e : Loaded load a) (v : View (buffers a) (bytes s.mem) (original a)) :
    s.mem.readSize .q (a.b.state + 912) = 1480 ∧
    s.mem.readSize .q (a.b.state + 920) = BitVec.ofNat 64 a.x.connections ∧
    s.mem.readSize .q (a.b.event + 16) = a.x.handle := by
  have agree := v.transfer e.geometry e.input
  have total : a.b.state.toNat + a.b.extent ≤ 2^64 := e.geometry.state
  have size : 1480 + a.x.connections * 2520 < a.b.extent := agree.size
  have fit0 : (a.b.state + 912).toNat + 8 ≤ 2^64 := by
    rw [BitVec.toNat_add,show (912 : Address).toNat = 912 by rfl]
    omega
  have fit1 : (a.b.state + 920).toNat + 8 ≤ 2^64 := by
    rw [BitVec.toNat_add,show (920 : Address).toNat = 920 by rfl]
    omega
  have fit2 : (a.b.event + 16).toNat + 8 ≤ 2^64 := subvalid e.geometry.event e.geometry.handle
  rw [read_word _ _ fit0,
      read_word _ _ fit1,
      read_word _ _ fit2]
  exact ⟨(agree.fields e.geometry).1,(agree.fields e.geometry).2,agree.handle e.geometry⟩

end Quic.OnOpenStream.X86_64
