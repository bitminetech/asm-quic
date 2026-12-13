import Models.QuicDerIntGetARM64
import Expected.QuicDerSigGetLinked

namespace Quic.DerSigGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)

def words : List (BitVec 32) :=
  (List.range (imageARM64.length / 4)).map fun i =>
    imageARM64[4 * i + 3]!.toBitVec ++ imageARM64[4 * i + 2]!.toBitVec ++
    imageARM64[4 * i + 1]!.toBitVec ++ imageARM64[4 * i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := address base (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def fetch (wrapper integer : Address) (s : State) : Option (Bool × Instr) :=
  (((program wrapper).fetchMem s.mem s.pc).map (fun inst => (false, inst))).orElse fun _ =>
    ((Quic.DerIntGet.ARM64.program integer).fetchMem s.mem s.pc).map (fun inst => (true, inst))

def observe (inst : Instr) (s : State) : Access :=
  match inst with
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16)⟩
  | .ldp .W64 _ _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none⟩
  | _ => Quic.DerIntGet.ARM64.observe inst s

def eval (wrapper integer : Address) (inInteger : Bool) (inst : Instr) (s : State) : State :=
  let p := if inInteger then Quic.DerIntGet.ARM64.program integer else program wrapper
  p.evalInst inst s

inductive Executes (wrapper integer : Address) : List Access → State → State → Prop where
  | stop (s : State) : Executes wrapper integer [] s s
  | next {es : List Access} {s t : State} {inInteger : Bool} {inst : Instr}
      (live : s.status = .Running) (loaded : fetch wrapper integer s = some (inInteger, inst))
      (tail : Executes wrapper integer es (eval wrapper integer inInteger inst s) t) :
      Executes wrapper integer (observe inst s :: es) s t

end Quic.DerSigGet.ARM64
