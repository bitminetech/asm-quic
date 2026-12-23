import Expected.QuicCopyX86_64
import Expected.QuicInitialInstallX86Entry
import Expected.QuicInitialKeysX86Child
import Expected.QuicInitialInstallMemory
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)


open Quic.InstallKeys (Direction)

structure CopyCode (base : Val) (s : Cpu) : Prop where
  loaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  separate : ∀ i < 11, free s (atByte (copyPC base) i)
  target : canonical (copyPC base) = true

end Quic.InitialInstall.X86_64
