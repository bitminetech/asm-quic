import Requirements.QuicPut24ARM64Contract
import Proofs.QuicPut24ARM64Trace

namespace Quic.Put24.ARM64

theorem machine_contract : MachineContract := by
  constructor
  · intro base s entry
    exact ⟨execute base s, entry_replay base s entry, expectedState_eq base s entry⟩
  · exact entry_reference
  · intro base s entry address d0 d1 d2
    obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
    exact whole_call_frame base s address readable w0 w1 w2 d0 d1 d2
  · exact access_grants
  · exact observations_public
  · exact output_depends_only_on_input
  · intro base s
    exact ⟨instruction_projection base s, instruction_projection_complete base s⟩
  · exact no_effect_trace

end Quic.Put24.ARM64
