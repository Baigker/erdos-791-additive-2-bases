import FixtureData
import FixtureTactic
open TwoBasisV2
namespace ActualV2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem strictProduct39 : checkLeafB2 p b39 prices39=true := by
  useFuelSort
  rfl
end ActualV2
