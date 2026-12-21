import Expected.QuicFramesOutRISCV64Images

namespace Quic.FramesOut.RISCV64
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Profile)

abbrev FullLog := Sum PendingLog (Sum AckLog (Sum MayElicit.Contract.Observations
  (Sum PutLog (Sum Quic.Put24.Contract.Public (Sum CopyLog (Sum RecordLog
    (Sum MarkLog (Sum AppLog (Sum SpaceLog Empty)))))))))

def fullCharge (p : Profile) : FullLog → Nat :=
  pendingCharge (ackCharge AckFrame.RISCV64.charge (Sum.elim List.length
    (varintCharge (lengthCharge p (copyCharge (recordCharge (markCharge
      (appCharge (AppFrames.Registered.charge p) (spaceCharge Empty.elim)))))))))

end Quic.FramesOut.RISCV64
