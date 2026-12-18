import Proofs.QuicOnStreamWriteX86Grant
import Proofs.QuicOnStreamWriteX86Calls

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem lookup_stack (k : LookupReady a s) :
    s.regs.rsp + 8 = frameBase a.b := by rw [k.sp,BitVec.sub_add_cancel]

end Quic.OnStreamWrite.X86_64
