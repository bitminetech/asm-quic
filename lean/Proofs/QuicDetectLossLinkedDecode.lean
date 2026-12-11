import Models.QuicDetectLossLinkedX86_64
import Models.QuicDetectLossLinkedRISCV64

namespace Quic.DetectLoss

theorem linkedX86Widths :
    let positions := LinkedArtifact.offsets .linuxX86
    let ends := positions.drop 1 ++ [LinkedArtifact.x86Image.length]
    (positions.zip ends).all (fun (start, stop) =>
      (X86_64.Linked.decode (LinkedArtifact.x86Image.drop start)).map X86.Instr.len == some (stop - start)) =
      true := by
  decide +kernel

theorem linkedRISCVWidths :
    let positions := LinkedArtifact.offsets .linuxRV
    let ends := positions.drop 1 ++ [LinkedArtifact.rvImage.length]
    (positions.zip ends).all (fun (start, stop) =>
      RISCV64.Linked.width start == stop - start) = true := by
  decide +kernel

end Quic.DetectLoss
