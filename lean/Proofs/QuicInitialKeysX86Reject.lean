import Proofs.QuicInitialKeysMemory
import Expected.QuicInitialKeysX86Outcome
import Proofs.QuicInitialKeysX86Bridge
import Proofs.QuicInitialKeysX86Init
namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def rejectLog (base : Val) (s : Cpu) := initLog base s ++ popLog base s.regs.rsp

theorem reject (e : Entry os base s) (bad : 20 < count s) :
    Run os base s (.reject (rejectLog base s)) := by
  obtain ⟨t,path,h⟩ := test e
  have pc : t.rip = base+50 := by rw [h.pc,if_neg (Nat.not_le.mpr bad)]
  have stable : Stable s t.mem := by rw [h.mem];exact fun _ _ => rfl
  obtain ⟨out,exit,mem,sp,ret,live,regs,res,df⟩ :=
    restorePath (t:=t) e ⟨pc,h.live,h.sp,stable⟩
  refine ⟨out,⟨bad,path.trans exit,rfl⟩,live,ret,sp,regs,df.trans h.df,?_⟩
  rw [res,h.status,mem,h.mem]
  exact rejected bad (fun _ off => Fixed.same Delta.refl e off)

#print axioms reject
end Quic.InitialKeys.X86_64
